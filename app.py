"""
BloodBridge: Blood Bank Resource Management System

SQLite-only Flask backend with pure server-rendered HTML/CSS (zero JavaScript):
- Role-based access control: Admin, Donor, and Recipient
- Registration, Login, Logout, and First-Run Admin setup
- Role-based dashboards, donor availability, blood requests, atomic request approvals,
  donation history, inventory management, and notifications
- Password hashing (Werkzeug), CSRF protection, session management, and input validation
"""

from __future__ import annotations

import argparse
import hmac
import os
import re
import secrets
import sqlite3
import uuid
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from functools import wraps
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

from flask import (
    Flask,
    abort,
    flash,
    g,
    jsonify,
    redirect,
    render_template_string,
    request,
    session,
    url_for,
)
from flask.sessions import SecureCookieSessionInterface
from werkzeug.middleware.proxy_fix import ProxyFix
from werkzeug.security import check_password_hash, generate_password_hash


# ---------------------------------------------------------------------------
# Constants & Clinical Domain Rules
# ---------------------------------------------------------------------------

BLOOD_GROUPS: Tuple[str, ...] = ("A+", "A-", "B+", "B-", "AB+", "AB-", "O+", "O-")
ROLES: Tuple[str, ...] = ("admin", "donor", "recipient")
PUBLIC_ROLES: Tuple[str, ...] = ("donor", "recipient")
AVAILABILITY_STATES: Tuple[str, ...] = ("Available", "Unavailable", "Cooldown")
URGENCY_LEVELS: Tuple[str, ...] = ("Normal", "Urgent", "Critical")
REQUEST_STATUSES: Tuple[str, ...] = ("Pending", "Approved", "Fulfilled", "Rejected", "Cancelled")
COMPONENT_TYPES: Tuple[str, ...] = ("Whole Blood", "Packed RBC", "Platelets", "Fresh Frozen Plasma")

# Clinical red blood cell compatibility: recipient_group -> compatible donor groups
COMPATIBLE_DONORS: Dict[str, Tuple[str, ...]] = {
    "O-": ("O-",),
    "O+": ("O-", "O+"),
    "A-": ("O-", "A-"),
    "A+": ("O-", "O+", "A-", "A+"),
    "B-": ("O-", "B-"),
    "B+": ("O-", "O+", "B-", "B+"),
    "AB-": ("O-", "A-", "B-", "AB-"),
    "AB+": ("O-", "O+", "A-", "A+", "B-", "B+", "AB-", "AB+"),
}

EMAIL_REGEX = re.compile(r"^[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}$")
PHONE_REGEX = re.compile(r"^[0-9+\-\s()]{7,20}$")


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")


def new_id(prefix: str = "") -> str:
    token = uuid.uuid4().hex[:10].upper()
    return f"{prefix}-{token}" if prefix else token


# ---------------------------------------------------------------------------
# Input Validation Helpers
# ---------------------------------------------------------------------------


def clean_text(value: Any, max_len: int = 200) -> str:
    if value is None:
        return ""
    text = str(value).strip()
    text = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]", "", text)
    return text[:max_len]


def validate_email(email: str) -> bool:
    return bool(email and len(email) <= 160 and EMAIL_REGEX.match(email))


def validate_phone(phone: str) -> bool:
    return bool(phone and PHONE_REGEX.match(phone))


def validate_blood_group(blood_group: str) -> bool:
    return blood_group in BLOOD_GROUPS


def validate_int_range(raw_value: Any, minimum: int, maximum: int) -> Optional[int]:
    try:
        parsed = int(str(raw_value).strip())
    except (TypeError, ValueError):
        return None
    if minimum <= parsed <= maximum:
        return parsed
    return None


# ---------------------------------------------------------------------------
# Local SQLite Storage Backend
# ---------------------------------------------------------------------------


class SQLiteStore:
    """Thread-safe local SQLite storage backend."""

    def __init__(self, db_path: str) -> None:
        self.db_path = db_path
        self._init_schema()

    @contextmanager
    def _conn(self):
        connection = sqlite3.connect(self.db_path, timeout=15)
        connection.row_factory = sqlite3.Row
        connection.execute("PRAGMA foreign_keys = ON")
        try:
            yield connection
            connection.commit()
        except Exception:
            connection.rollback()
            raise
        finally:
            connection.close()

    def _init_schema(self) -> None:
        with self._conn() as conn:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS users (
                    id TEXT PRIMARY KEY,
                    full_name TEXT NOT NULL,
                    email TEXT NOT NULL UNIQUE,
                    password_hash TEXT NOT NULL,
                    role TEXT NOT NULL CHECK (role IN ('admin', 'donor', 'recipient')),
                    blood_group TEXT NOT NULL,
                    phone TEXT NOT NULL,
                    city TEXT NOT NULL,
                    availability TEXT NOT NULL DEFAULT 'Available',
                    last_donation_date TEXT DEFAULT '',
                    total_donations INTEGER NOT NULL DEFAULT 0,
                    created_at TEXT NOT NULL
                );

                CREATE TABLE IF NOT EXISTS inventory (
                    blood_group TEXT PRIMARY KEY,
                    units_available INTEGER NOT NULL DEFAULT 0,
                    minimum_threshold INTEGER NOT NULL DEFAULT 5,
                    storage_location TEXT NOT NULL DEFAULT 'Main Cold Vault',
                    last_updated_by TEXT NOT NULL DEFAULT 'System Initialization',
                    last_updated_at TEXT NOT NULL,
                    notes TEXT NOT NULL DEFAULT ''
                );

                CREATE TABLE IF NOT EXISTS blood_requests (
                    id TEXT PRIMARY KEY,
                    recipient_id TEXT NOT NULL,
                    recipient_name TEXT NOT NULL,
                    recipient_email TEXT NOT NULL,
                    hospital_name TEXT NOT NULL,
                    blood_group TEXT NOT NULL,
                    units_requested INTEGER NOT NULL,
                    urgency TEXT NOT NULL,
                    clinical_notes TEXT NOT NULL DEFAULT '',
                    status TEXT NOT NULL DEFAULT 'Pending',
                    reviewed_by TEXT NOT NULL DEFAULT '',
                    decision_note TEXT NOT NULL DEFAULT '',
                    created_at TEXT NOT NULL,
                    updated_at TEXT NOT NULL,
                    FOREIGN KEY (recipient_id) REFERENCES users(id) ON DELETE CASCADE
                );

                CREATE TABLE IF NOT EXISTS donations (
                    id TEXT PRIMARY KEY,
                    donor_id TEXT NOT NULL,
                    donor_name TEXT NOT NULL,
                    donor_email TEXT NOT NULL,
                    blood_group TEXT NOT NULL,
                    units_donated INTEGER NOT NULL,
                    component_type TEXT NOT NULL,
                    donation_center TEXT NOT NULL,
                    donation_date TEXT NOT NULL,
                    status TEXT NOT NULL,
                    verified_by TEXT NOT NULL DEFAULT '',
                    notes TEXT NOT NULL DEFAULT '',
                    created_at TEXT NOT NULL,
                    FOREIGN KEY (donor_id) REFERENCES users(id) ON DELETE CASCADE
                );

                CREATE TABLE IF NOT EXISTS pledges (
                    id TEXT PRIMARY KEY,
                    request_id TEXT NOT NULL,
                    donor_id TEXT NOT NULL,
                    donor_name TEXT NOT NULL,
                    donor_blood_group TEXT NOT NULL,
                    donor_phone TEXT NOT NULL,
                    donor_city TEXT NOT NULL,
                    message TEXT NOT NULL DEFAULT '',
                    status TEXT NOT NULL DEFAULT 'Pledged',
                    created_at TEXT NOT NULL,
                    FOREIGN KEY (request_id) REFERENCES blood_requests(id) ON DELETE CASCADE,
                    FOREIGN KEY (donor_id) REFERENCES users(id) ON DELETE CASCADE
                );

                CREATE TABLE IF NOT EXISTS notifications (
                    id TEXT PRIMARY KEY,
                    user_id TEXT NOT NULL,
                    title TEXT NOT NULL,
                    message TEXT NOT NULL,
                    category TEXT NOT NULL DEFAULT 'info',
                    is_read INTEGER NOT NULL DEFAULT 0,
                    created_at TEXT NOT NULL,
                    FOREIGN KEY (user_id) REFERENCES users(id) ON DELETE CASCADE
                );
                """
            )
            now = utc_now_iso()
            for bg in BLOOD_GROUPS:
                conn.execute(
                    """
                    INSERT OR IGNORE INTO inventory (
                        blood_group, units_available, minimum_threshold,
                        storage_location, last_updated_by, last_updated_at, notes
                    ) VALUES (?, 0, 5, 'Main Cold Vault', 'System Initialization', ?, 'Initialized empty slot')
                    """,
                    (bg, now),
                )

    # --- Users ---

    def count_admins(self) -> int:
        with self._conn() as conn:
            row = conn.execute("SELECT COUNT(*) AS cnt FROM users WHERE role = 'admin'").fetchone()
            return int(row["cnt"]) if row else 0

    def get_user_by_email(self, email: str) -> Optional[Dict[str, Any]]:
        with self._conn() as conn:
            row = conn.execute(
                "SELECT * FROM users WHERE lower(email) = lower(?)", (email,)
            ).fetchone()
            return dict(row) if row else None

    def get_user_by_id(self, user_id: str) -> Optional[Dict[str, Any]]:
        with self._conn() as conn:
            row = conn.execute("SELECT * FROM users WHERE id = ?", (user_id,)).fetchone()
            return dict(row) if row else None

    def create_user(self, user_data: Dict[str, Any]) -> Dict[str, Any]:
        with self._conn() as conn:
            conn.execute(
                """
                INSERT INTO users (
                    id, full_name, email, password_hash, role, blood_group,
                    phone, city, availability, last_donation_date, total_donations, created_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    user_data["id"],
                    user_data["full_name"],
                    user_data["email"].lower(),
                    user_data["password_hash"],
                    user_data["role"],
                    user_data["blood_group"],
                    user_data["phone"],
                    user_data["city"],
                    user_data.get("availability", "Available"),
                    user_data.get("last_donation_date", ""),
                    user_data.get("total_donations", 0),
                    user_data["created_at"],
                ),
            )
        return user_data

    def update_user_password_hash(self, user_id: str, password_hash: str) -> None:
        with self._conn() as conn:
            conn.execute(
                "UPDATE users SET password_hash = ? WHERE id = ?",
                (password_hash, user_id),
            )

    def list_users(
        self,
        role: Optional[str] = None,
        blood_group: Optional[str] = None,
        availability: Optional[str] = None,
    ) -> List[Dict[str, Any]]:
        query = "SELECT * FROM users WHERE 1=1"
        params: List[Any] = []
        if role:
            query += " AND role = ?"
            params.append(role)
        if blood_group:
            query += " AND blood_group = ?"
            params.append(blood_group)
        if availability:
            query += " AND availability = ?"
            params.append(availability)
        query += " ORDER BY created_at DESC"
        with self._conn() as conn:
            rows = conn.execute(query, tuple(params)).fetchall()
            return [dict(r) for r in rows]

    def update_donor_profile(
        self,
        user_id: str,
        availability: str,
        blood_group: str,
        phone: str,
        city: str,
    ) -> None:
        with self._conn() as conn:
            conn.execute(
                """
                UPDATE users
                SET availability = ?, blood_group = ?, phone = ?, city = ?
                WHERE id = ? AND role = 'donor'
                """,
                (availability, blood_group, phone, city, user_id),
            )

    # --- Inventory ---

    def list_inventory(self) -> List[Dict[str, Any]]:
        with self._conn() as conn:
            rows = conn.execute("SELECT * FROM inventory").fetchall()
            items = [dict(r) for r in rows]
        order_index = {bg: idx for idx, bg in enumerate(BLOOD_GROUPS)}
        items.sort(key=lambda x: order_index.get(x["blood_group"], 99))
        for item in items:
            units = int(item["units_available"])
            threshold = int(item["minimum_threshold"])
            if units == 0:
                item["stock_status"] = "Out of Stock"
                item["stock_level"] = "critical"
            elif units < threshold:
                item["stock_status"] = "Low Stock"
                item["stock_level"] = "warning"
            else:
                item["stock_status"] = "Adequate"
                item["stock_level"] = "healthy"
        return items

    def update_inventory(
        self,
        blood_group: str,
        operation: str,
        units: int,
        minimum_threshold: int,
        storage_location: str,
        updated_by: str,
        notes: str,
    ) -> Tuple[bool, str]:
        with self._conn() as conn:
            row = conn.execute(
                "SELECT units_available FROM inventory WHERE blood_group = ?", (blood_group,)
            ).fetchone()
            if not row:
                return False, f"Unknown blood group: {blood_group}"
            current = int(row["units_available"])
            if operation == "add":
                new_units = current + units
            elif operation == "deduct":
                if current < units:
                    return False, f"Cannot deduct {units} units of {blood_group}; only {current} available."
                new_units = current - units
            elif operation == "set":
                new_units = units
            else:
                return False, "Invalid inventory operation."

            conn.execute(
                """
                UPDATE inventory
                SET units_available = ?, minimum_threshold = ?, storage_location = ?,
                    last_updated_by = ?, last_updated_at = ?, notes = ?
                WHERE blood_group = ?
                """,
                (
                    new_units,
                    minimum_threshold,
                    storage_location,
                    updated_by,
                    utc_now_iso(),
                    notes,
                    blood_group,
                ),
            )
            return True, f"{blood_group} inventory updated to {new_units} unit(s)."

    # --- Blood Requests ---

    def create_request(self, req_data: Dict[str, Any]) -> Dict[str, Any]:
        with self._conn() as conn:
            conn.execute(
                """
                INSERT INTO blood_requests (
                    id, recipient_id, recipient_name, recipient_email, hospital_name,
                    blood_group, units_requested, urgency, clinical_notes, status,
                    reviewed_by, decision_note, created_at, updated_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, 'Pending', '', '', ?, ?)
                """,
                (
                    req_data["id"],
                    req_data["recipient_id"],
                    req_data["recipient_name"],
                    req_data["recipient_email"],
                    req_data["hospital_name"],
                    req_data["blood_group"],
                    req_data["units_requested"],
                    req_data["urgency"],
                    req_data["clinical_notes"],
                    req_data["created_at"],
                    req_data["updated_at"],
                ),
            )
        return req_data

    def get_request_by_id(self, req_id: str) -> Optional[Dict[str, Any]]:
        with self._conn() as conn:
            row = conn.execute(
                "SELECT * FROM blood_requests WHERE id = ?", (req_id,)
            ).fetchone()
            return dict(row) if row else None

    def list_requests(
        self,
        recipient_id: Optional[str] = None,
        status_filter: Optional[str] = None,
        urgency_filter: Optional[str] = None,
    ) -> List[Dict[str, Any]]:
        query = "SELECT * FROM blood_requests WHERE 1=1"
        params: List[Any] = []
        if recipient_id:
            query += " AND recipient_id = ?"
            params.append(recipient_id)
        if status_filter:
            query += " AND status = ?"
            params.append(status_filter)
        if urgency_filter:
            query += " AND urgency = ?"
            params.append(urgency_filter)
        query += " ORDER BY created_at DESC"
        with self._conn() as conn:
            rows = conn.execute(query, tuple(params)).fetchall()
            return [dict(r) for r in rows]

    def approve_request_atomic(
        self, req_id: str, admin_name: str, decision_note: str
    ) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        """Atomically verifies inventory and deducts requested units when approving."""
        with self._conn() as conn:
            req_row = conn.execute(
                "SELECT * FROM blood_requests WHERE id = ?", (req_id,)
            ).fetchone()
            if not req_row:
                return False, "Blood request not found.", None
            req_dict = dict(req_row)
            if req_dict["status"] != "Pending":
                return False, f"Request {req_id} is already {req_dict['status']}.", None

            inv_row = conn.execute(
                "SELECT units_available FROM inventory WHERE blood_group = ?",
                (req_dict["blood_group"],),
            ).fetchone()
            available = int(inv_row["units_available"]) if inv_row else 0
            needed = int(req_dict["units_requested"])
            if available < needed:
                return (
                    False,
                    f"Insufficient {req_dict['blood_group']} stock ({available} available, {needed} requested). Restock inventory first.",
                    None,
                )

            now = utc_now_iso()
            conn.execute(
                """
                UPDATE inventory
                SET units_available = units_available - ?,
                    last_updated_by = ?,
                    last_updated_at = ?,
                    notes = ?
                WHERE blood_group = ?
                """,
                (
                    needed,
                    admin_name,
                    now,
                    f"Allocated {needed} unit(s) to request {req_id}",
                    req_dict["blood_group"],
                ),
            )
            conn.execute(
                """
                UPDATE blood_requests
                SET status = 'Approved', reviewed_by = ?, decision_note = ?, updated_at = ?
                WHERE id = ?
                """,
                (admin_name, decision_note or "Approved and units allocated.", now, req_id),
            )
            req_dict["status"] = "Approved"
            req_dict["reviewed_by"] = admin_name
            req_dict["decision_note"] = decision_note or "Approved and units allocated."
            req_dict["updated_at"] = now
            return True, f"Request {req_id} approved and {needed} unit(s) allocated.", req_dict

    def update_request_status(
        self, req_id: str, new_status: str, actor_name: str, decision_note: str
    ) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        with self._conn() as conn:
            req_row = conn.execute(
                "SELECT * FROM blood_requests WHERE id = ?", (req_id,)
            ).fetchone()
            if not req_row:
                return False, "Blood request not found.", None
            req_dict = dict(req_row)
            current_status = req_dict["status"]

            if new_status == "Rejected" and current_status != "Pending":
                return False, "Only Pending requests can be rejected.", None
            if new_status == "Fulfilled" and current_status != "Approved":
                return False, "Only Approved requests can be marked Fulfilled.", None
            if new_status == "Cancelled" and current_status != "Pending":
                return False, "Only Pending requests can be cancelled.", None

            now = utc_now_iso()
            conn.execute(
                """
                UPDATE blood_requests
                SET status = ?, reviewed_by = ?, decision_note = ?, updated_at = ?
                WHERE id = ?
                """,
                (new_status, actor_name, decision_note, now, req_id),
            )
            req_dict["status"] = new_status
            req_dict["reviewed_by"] = actor_name
            req_dict["decision_note"] = decision_note
            req_dict["updated_at"] = now
            return True, f"Request {req_id} marked as {new_status}.", req_dict

    # --- Donations ---

    def create_donation(self, donation_data: Dict[str, Any], increment_stock: bool = False) -> None:
        with self._conn() as conn:
            conn.execute(
                """
                INSERT INTO donations (
                    id, donor_id, donor_name, donor_email, blood_group,
                    units_donated, component_type, donation_center, donation_date,
                    status, verified_by, notes, created_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    donation_data["id"],
                    donation_data["donor_id"],
                    donation_data["donor_name"],
                    donation_data["donor_email"],
                    donation_data["blood_group"],
                    donation_data["units_donated"],
                    donation_data["component_type"],
                    donation_data["donation_center"],
                    donation_data["donation_date"],
                    donation_data["status"],
                    donation_data.get("verified_by", ""),
                    donation_data.get("notes", ""),
                    donation_data["created_at"],
                ),
            )
            if increment_stock and donation_data["status"] == "Completed":
                now = utc_now_iso()
                conn.execute(
                    """
                    UPDATE inventory
                    SET units_available = units_available + ?,
                        last_updated_by = ?,
                        last_updated_at = ?,
                        notes = ?
                    WHERE blood_group = ?
                    """,
                    (
                        donation_data["units_donated"],
                        donation_data.get("verified_by", "Admin"),
                        now,
                        f"Donation {donation_data['id']} completed",
                        donation_data["blood_group"],
                    ),
                )
                conn.execute(
                    """
                    UPDATE users
                    SET total_donations = total_donations + 1,
                        last_donation_date = ?
                    WHERE id = ?
                    """,
                    (donation_data["donation_date"], donation_data["donor_id"]),
                )

    def verify_donation(self, donation_id: str, admin_name: str) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        with self._conn() as conn:
            row = conn.execute("SELECT * FROM donations WHERE id = ?", (donation_id,)).fetchone()
            if not row:
                return False, "Donation record not found.", None
            donation = dict(row)
            if donation["status"] != "Scheduled":
                return False, f"Donation {donation_id} is already {donation['status']}.", None

            now = utc_now_iso()
            conn.execute(
                "UPDATE donations SET status = 'Completed', verified_by = ? WHERE id = ?",
                (admin_name, donation_id),
            )
            conn.execute(
                """
                UPDATE inventory
                SET units_available = units_available + ?,
                    last_updated_by = ?,
                    last_updated_at = ?,
                    notes = ?
                WHERE blood_group = ?
                """,
                (
                    donation["units_donated"],
                    admin_name,
                    now,
                    f"Verified donation {donation_id}",
                    donation["blood_group"],
                ),
            )
            conn.execute(
                """
                UPDATE users
                SET total_donations = total_donations + 1,
                    last_donation_date = ?
                WHERE id = ?
                """,
                (donation["donation_date"], donation["donor_id"]),
            )
            donation["status"] = "Completed"
            donation["verified_by"] = admin_name
            return True, f"Donation {donation_id} verified and added to {donation['blood_group']} stock.", donation

    def list_donations(self, donor_id: Optional[str] = None) -> List[Dict[str, Any]]:
        query = "SELECT * FROM donations"
        params: List[Any] = []
        if donor_id:
            query += " WHERE donor_id = ?"
            params.append(donor_id)
        query += " ORDER BY created_at DESC"
        with self._conn() as conn:
            rows = conn.execute(query, tuple(params)).fetchall()
            return [dict(r) for r in rows]

    # --- Pledges ---

    def create_pledge(self, pledge_data: Dict[str, Any]) -> Tuple[bool, str]:
        with self._conn() as conn:
            existing = conn.execute(
                "SELECT id FROM pledges WHERE request_id = ? AND donor_id = ?",
                (pledge_data["request_id"], pledge_data["donor_id"]),
            ).fetchone()
            if existing:
                return False, "You have already submitted a pledge for this blood request."
            conn.execute(
                """
                INSERT INTO pledges (
                    id, request_id, donor_id, donor_name, donor_blood_group,
                    donor_phone, donor_city, message, status, created_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, 'Pledged', ?)
                """,
                (
                    pledge_data["id"],
                    pledge_data["request_id"],
                    pledge_data["donor_id"],
                    pledge_data["donor_name"],
                    pledge_data["donor_blood_group"],
                    pledge_data["donor_phone"],
                    pledge_data["donor_city"],
                    pledge_data["message"],
                    pledge_data["created_at"],
                ),
            )
            return True, "Donation pledge submitted. An administrator will coordinate scheduling."

    def list_pledges(self, donor_id: Optional[str] = None) -> List[Dict[str, Any]]:
        query = "SELECT * FROM pledges"
        params: List[Any] = []
        if donor_id:
            query += " WHERE donor_id = ?"
            params.append(donor_id)
        query += " ORDER BY created_at DESC"
        with self._conn() as conn:
            rows = conn.execute(query, tuple(params)).fetchall()
            return [dict(r) for r in rows]

    # --- Notifications ---

    def create_notification(
        self,
        user_id: str,
        title: str,
        message: str,
        category: str = "info",
    ) -> None:
        with self._conn() as conn:
            conn.execute(
                """
                INSERT INTO notifications (
                    id, user_id, title, message, category, is_read, created_at
                ) VALUES (?, ?, ?, ?, ?, 0, ?)
                """,
                (new_id("NTF"), user_id, title, message, category, utc_now_iso()),
            )

    def list_notifications(self, user_id: str) -> List[Dict[str, Any]]:
        with self._conn() as conn:
            rows = conn.execute(
                "SELECT * FROM notifications WHERE user_id = ? ORDER BY created_at DESC LIMIT 50",
                (user_id,),
            ).fetchall()
            return [dict(r) for r in rows]

    def count_unread_notifications(self, user_id: str) -> int:
        with self._conn() as conn:
            row = conn.execute(
                "SELECT COUNT(*) AS cnt FROM notifications WHERE user_id = ? AND is_read = 0",
                (user_id,),
            ).fetchone()
            return int(row["cnt"]) if row else 0

    def mark_notification_read(self, notif_id: str, user_id: str) -> None:
        with self._conn() as conn:
            conn.execute(
                "UPDATE notifications SET is_read = 1 WHERE id = ? AND user_id = ?",
                (notif_id, user_id),
            )

    def mark_all_notifications_read(self, user_id: str) -> None:
        with self._conn() as conn:
            conn.execute("UPDATE notifications SET is_read = 1 WHERE user_id = ?", (user_id,))


# ---------------------------------------------------------------------------
# Flask Application Factory
# ---------------------------------------------------------------------------


class IframeAwareSessionInterface(SecureCookieSessionInterface):
    """Emits SameSite=None; Secure cookies over HTTPS proxies/iframes and SameSite=Lax over HTTP."""

    @staticmethod
    def _is_https_request() -> bool:
        forwarded_proto = request.headers.get("X-Forwarded-Proto", "").split(",")[0].strip().lower()
        return bool(request.is_secure or forwarded_proto == "https")

    def get_cookie_secure(self, flask_app: Flask) -> bool:
        return self._is_https_request()

    def get_cookie_samesite(self, flask_app: Flask) -> str:
        return "None" if self._is_https_request() else "Lax"


INDEX_HTML_PATH = Path(__file__).resolve().parent / "index.html"


def create_app() -> Flask:
    app = Flask(__name__)

    secret_key = os.environ.get("FLASK_SECRET_KEY", "").strip() or secrets.token_hex(32)
    app.config["SECRET_KEY"] = secret_key
    app.config["SESSION_COOKIE_HTTPONLY"] = True
    app.config["SESSION_COOKIE_SAMESITE"] = "Lax"
    app.config["SESSION_COOKIE_SECURE"] = False
    app.config["PERMANENT_SESSION_LIFETIME"] = timedelta(hours=8)
    app.session_interface = IframeAwareSessionInterface()

    app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1, x_host=1, x_prefix=1)  # type: ignore[method-assign]

    db_path = os.environ.get("SQLITE_DB_PATH", "bloodbridge.db").strip() or "bloodbridge.db"
    store = SQLiteStore(db_path)
    app.extensions["store"] = store

    def render_app_page(**context: Any) -> str:
        html_source = INDEX_HTML_PATH.read_text(encoding="utf-8")
        return render_template_string(html_source, **context)

    def _sync_env_admin() -> None:
        env_email = clean_text(
            os.environ.get("BLOODBRIDGE_ADMIN_EMAIL") or os.environ.get("ADMIN_EMAIL"),
            160,
        ).lower()
        env_pw = os.environ.get("BLOODBRIDGE_ADMIN_PASSWORD") or os.environ.get("ADMIN_PASSWORD", "")
        env_name = clean_text(
            os.environ.get("BLOODBRIDGE_ADMIN_NAME") or os.environ.get("ADMIN_NAME"),
            100,
        ) or "BloodBridge Administrator"
        if env_email and validate_email(env_email) and len(env_pw) >= 8:
            existing = store.get_user_by_email(env_email)
            if not existing:
                store.create_user(
                    {
                        "id": new_id("ADM"),
                        "full_name": env_name,
                        "email": env_email,
                        "password_hash": generate_password_hash(env_pw),
                        "role": "admin",
                        "blood_group": "O+",
                        "phone": "+10000000000",
                        "city": "Central Bank",
                        "availability": "Unavailable",
                        "last_donation_date": "",
                        "total_donations": 0,
                        "created_at": utc_now_iso(),
                    }
                )
            elif existing.get("role") == "admin" and not check_password_hash(existing["password_hash"], env_pw):
                store.update_user_password_hash(existing["id"], generate_password_hash(env_pw))

    _sync_env_admin()

    def get_store() -> SQLiteStore:
        return app.extensions["store"]

    def get_csrf_token() -> str:
        token = session.get("_csrf_token")
        if not token:
            token = secrets.token_urlsafe(32)
            session["_csrf_token"] = token
        return token

    @app.context_processor
    def inject_globals() -> Dict[str, Any]:
        user = getattr(g, "current_user", None)
        unread_count = get_store().count_unread_notifications(user["id"]) if user else 0
        return {
            "csrf_token": get_csrf_token(),
            "current_user": user,
            "unread_count": unread_count,
            "blood_groups": BLOOD_GROUPS,
            "availability_states": AVAILABILITY_STATES,
            "urgency_levels": URGENCY_LEVELS,
            "component_types": COMPONENT_TYPES,
            "compatible_donors": COMPATIBLE_DONORS,
        }

    @app.before_request
    def load_user_and_verify_csrf() -> None:
        g.current_user = None
        user_id = session.get("user_id")
        if user_id:
            user = get_store().get_user_by_id(user_id)
            if user:
                g.current_user = user
            else:
                session.clear()

        if request.method in ("POST", "PUT", "PATCH", "DELETE"):
            sent_token = request.form.get("csrf_token", "")
            session_token = session.get("_csrf_token", "")
            if not sent_token or not session_token or not hmac.compare_digest(sent_token, session_token):
                abort(400, description="Security validation failed (invalid or missing CSRF token).")

    @app.after_request
    def apply_security_headers(response):
        response.headers["X-Content-Type-Options"] = "nosniff"
        response.headers["Referrer-Policy"] = "strict-origin-when-cross-origin"
        response.headers["Content-Security-Policy"] = (
            "default-src 'self'; "
            "style-src 'self' 'unsafe-inline'; "
            "img-src 'self' data:; "
            "script-src 'none'; "
            "form-action 'self'; "
            "base-uri 'self';"
        )
        return response

    # -----------------------------------------------------------------------
    # Auth Decorators & Notification Dispatch Helper
    # -----------------------------------------------------------------------

    def login_required(view_func: Callable[..., Any]) -> Callable[..., Any]:
        @wraps(view_func)
        def wrapped(*args: Any, **kwargs: Any) -> Any:
            if not getattr(g, "current_user", None):
                flash("Please sign in to access your BloodBridge workspace.", "warning")
                return redirect(url_for("login"))
            return view_func(*args, **kwargs)

        return wrapped

    def role_required(*allowed_roles: str) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
        def decorator(view_func: Callable[..., Any]) -> Callable[..., Any]:
            @wraps(view_func)
            def wrapped(*args: Any, **kwargs: Any) -> Any:
                user = getattr(g, "current_user", None)
                if not user:
                    flash("Please sign in to continue.", "warning")
                    return redirect(url_for("login"))
                if user.get("role") not in allowed_roles:
                    abort(403, description="You do not have permission to perform this action.")
                return view_func(*args, **kwargs)

            return wrapped

        return decorator

    def notify_users(
        target_users: List[Dict[str, Any]],
        title: str,
        message: str,
        category: str = "info",
    ) -> None:
        current_store = get_store()
        for target in target_users:
            current_store.create_notification(
                user_id=target["id"],
                title=title,
                message=message,
                category=category,
            )

    # -----------------------------------------------------------------------
    # Public & Auth Routes
    # -----------------------------------------------------------------------

    @app.route("/health", methods=["GET"])
    def health():
        return jsonify(
            {
                "status": "ok",
                "service": "BloodBridge",
                "storage": "SQLite",
                "timestamp": utc_now_iso(),
            }
        )

    @app.route("/", methods=["GET"])
    def home():
        current_store = get_store()
        inventory = current_store.list_inventory()
        donors = current_store.list_users(role="donor")
        available_donors = [d for d in donors if d.get("availability") == "Available"]
        all_requests = current_store.list_requests()
        pending_count = sum(1 for r in all_requests if r.get("status") == "Pending")
        fulfilled_count = sum(1 for r in all_requests if r.get("status") == "Fulfilled")
        total_units = sum(int(i["units_available"]) for i in inventory)
        return render_app_page(
            active_page="home",
            inventory=inventory,
            total_units=total_units,
            available_donors_count=len(available_donors),
            total_donors_count=len(donors),
            pending_count=pending_count,
            fulfilled_count=fulfilled_count,
        )

    @app.route("/register", methods=["GET", "POST"])
    def register():
        user = getattr(g, "current_user", None)
        if user:
            return redirect(url_for("admin_dashboard" if user["role"] == "admin" else "dashboard"))

        current_store = get_store()
        preselected_role = clean_text(request.args.get("role"), 20).lower()
        if preselected_role not in PUBLIC_ROLES:
            preselected_role = "donor"

        if request.method == "POST":
            full_name = clean_text(request.form.get("full_name"), 100)
            email = clean_text(request.form.get("email"), 160).lower()
            password = request.form.get("password", "")
            confirm_password = request.form.get("confirm_password", "")
            role = clean_text(request.form.get("role"), 20).lower()
            blood_group = clean_text(request.form.get("blood_group"), 5)
            phone = clean_text(request.form.get("phone"), 25)
            city = clean_text(request.form.get("city"), 80)

            errors: List[str] = []
            if len(full_name) < 2:
                errors.append("Full name must be at least 2 characters.")
            if not validate_email(email):
                errors.append("Enter a valid email address.")
            if len(password) < 8:
                errors.append("Password must be at least 8 characters long.")
            if password != confirm_password:
                errors.append("Passwords do not match.")
            if role not in PUBLIC_ROLES:
                errors.append("Public registration is available for Donor and Recipient accounts only.")
            if not validate_blood_group(blood_group):
                errors.append("Select a valid blood group.")
            if not validate_phone(phone):
                errors.append("Enter a valid phone number (7–20 digits/characters).")
            if len(city) < 2:
                errors.append("Enter your city or hospital region.")

            if not errors and current_store.get_user_by_email(email):
                errors.append("An account with this email address already exists.")

            if errors:
                for err in errors:
                    flash(err, "error")
                return render_app_page(
                    active_page="register",
                    form_data={
                        "full_name": full_name,
                        "email": email,
                        "role": role if role in PUBLIC_ROLES else preselected_role,
                        "blood_group": blood_group,
                        "phone": phone,
                        "city": city,
                    },
                )

            user_id = new_id("USR")
            new_user = {
                "id": user_id,
                "full_name": full_name,
                "email": email,
                "password_hash": generate_password_hash(password),
                "role": role,
                "blood_group": blood_group,
                "phone": phone,
                "city": city,
                "availability": "Available" if role == "donor" else "Unavailable",
                "last_donation_date": "",
                "total_donations": 0,
                "created_at": utc_now_iso(),
            }
            current_store.create_user(new_user)
            current_store.create_notification(
                user_id=user_id,
                title="Welcome to BloodBridge",
                message=f"Your {role.title()} account ({blood_group}) is active.",
                category="success",
            )

            csrf_token = get_csrf_token()
            session.clear()
            session["_csrf_token"] = csrf_token
            session["user_id"] = user_id
            session.permanent = True

            flash(f"Account created successfully. Welcome, {full_name}.", "success")
            return redirect(url_for("dashboard"))

        return render_app_page(active_page="register", form_data={"role": preselected_role})

    @app.route("/login", methods=["GET", "POST"])
    def login():
        current = getattr(g, "current_user", None)
        if current:
            return redirect(url_for("admin_dashboard" if current["role"] == "admin" else "dashboard"))

        selected_role = clean_text(request.args.get("role"), 20).lower()
        if selected_role not in PUBLIC_ROLES:
            selected_role = ""

        if request.method == "POST":
            email = clean_text(request.form.get("email"), 160).lower()
            password = request.form.get("password", "")
            expected_role = clean_text(request.form.get("expected_role"), 20).lower()
            if expected_role not in PUBLIC_ROLES:
                expected_role = ""

            if not validate_email(email) or not password:
                flash("Enter both a valid email address and password.", "error")
                return render_app_page(
                    active_page="login",
                    form_email=email,
                    selected_role=expected_role,
                )

            user = get_store().get_user_by_email(email)
            if not user or user["role"] not in PUBLIC_ROLES or not check_password_hash(user["password_hash"], password):
                flash("Invalid email or password.", "error")
                return render_app_page(
                    active_page="login",
                    form_email=email,
                    selected_role=expected_role,
                )

            if expected_role and user["role"] != expected_role:
                flash(
                    f"This account is registered as {user['role'].title()}, not {expected_role.title()}. "
                    f"Please sign in with the {user['role'].title()} option.",
                    "warning",
                )
                return render_app_page(
                    active_page="login",
                    form_email=email,
                    selected_role=user["role"],
                )

            csrf_token = get_csrf_token()
            session.clear()
            session["_csrf_token"] = csrf_token
            session["user_id"] = user["id"]
            session.permanent = True

            flash(f"Signed in as {user['full_name']} ({user['role'].title()}).", "success")
            return redirect(url_for("dashboard"))

        return render_app_page(
            active_page="login",
            form_email="",
            selected_role=selected_role,
        )

    @app.route("/admin/login", methods=["GET", "POST"])
    def admin_login():
        current = getattr(g, "current_user", None)
        if current:
            if current["role"] == "admin":
                return redirect(url_for("admin_dashboard"))
            abort(403, description="Administrator access required.")

        current_store = get_store()
        admin_exists = current_store.count_admins() > 0

        if request.method == "POST":
            action = clean_text(request.form.get("action"), 20).lower()

            if action == "setup":
                if admin_exists:
                    flash("An administrator account is already configured. Please sign in.", "warning")
                    return redirect(url_for("admin_login"))

                full_name = clean_text(request.form.get("full_name"), 100)
                email = clean_text(request.form.get("email"), 160).lower()
                password = request.form.get("password", "")
                confirm_password = request.form.get("confirm_password", "")

                errors: List[str] = []
                if len(full_name) < 2:
                    errors.append("Administrator name must be at least 2 characters.")
                if not validate_email(email):
                    errors.append("Enter a valid administrator email address.")
                if len(password) < 8:
                    errors.append("Password must be at least 8 characters long.")
                if password != confirm_password:
                    errors.append("Passwords do not match.")
                if not errors and current_store.get_user_by_email(email):
                    errors.append("An account with this email already exists.")

                if errors:
                    for err in errors:
                        flash(err, "error")
                    return render_app_page(
                        active_page="admin_login",
                        admin_exists=False,
                        form_email=email,
                        form_name=full_name,
                    )

                admin_id = new_id("ADM")
                current_store.create_user(
                    {
                        "id": admin_id,
                        "full_name": full_name,
                        "email": email,
                        "password_hash": generate_password_hash(password),
                        "role": "admin",
                        "blood_group": "O+",
                        "phone": "+10000000000",
                        "city": "Central Blood Bank",
                        "availability": "Unavailable",
                        "last_donation_date": "",
                        "total_donations": 0,
                        "created_at": utc_now_iso(),
                    }
                )
                csrf_token = get_csrf_token()
                session.clear()
                session["_csrf_token"] = csrf_token
                session["user_id"] = admin_id
                session.permanent = True
                flash(f"Administrator account initialized. Welcome, {full_name}.", "success")
                return redirect(url_for("admin_dashboard"))

            # Standard Admin Sign-In
            email = clean_text(request.form.get("email"), 160).lower()
            password = request.form.get("password", "")
            if not validate_email(email) or not password:
                flash("Enter valid administrator credentials.", "error")
                return render_app_page(
                    active_page="admin_login",
                    admin_exists=admin_exists,
                    form_email=email,
                    form_name="",
                )

            user = current_store.get_user_by_email(email)
            if not user or user["role"] != "admin" or not check_password_hash(user["password_hash"], password):
                flash("Unauthorized or invalid administrator credentials.", "error")
                return render_app_page(
                    active_page="admin_login",
                    admin_exists=admin_exists,
                    form_email=email,
                    form_name="",
                )

            csrf_token = get_csrf_token()
            session.clear()
            session["_csrf_token"] = csrf_token
            session["user_id"] = user["id"]
            session.permanent = True
            flash(f"Signed in to Administrator Portal as {user['full_name']}.", "success")
            return redirect(url_for("admin_dashboard"))

        return render_app_page(
            active_page="admin_login",
            admin_exists=admin_exists,
            form_email="",
            form_name="",
        )

    @app.route("/logout", methods=["POST"])
    @login_required
    def logout():
        was_admin = getattr(g, "current_user", {}).get("role") == "admin"
        session.clear()
        flash("You have been signed out securely.", "info")
        return redirect(url_for("admin_login" if was_admin else "home"))

    # -----------------------------------------------------------------------
    # Role-Based Dashboard Routes
    # -----------------------------------------------------------------------

    @app.route("/admin/dashboard", methods=["GET"])
    @role_required("admin")
    def admin_dashboard():
        user = g.current_user
        current_store = get_store()
        inventory = current_store.list_inventory()
        notifications = current_store.list_notifications(user["id"])

        requested_tab = clean_text(request.args.get("tab"), 30).lower()
        valid_tabs = {"overview", "inventory", "requests", "donors", "donations", "notifications"}
        tab = requested_tab if requested_tab in valid_tabs else "overview"

        donor_bg_filter = clean_text(request.args.get("donor_bg"), 5)
        donor_avail_filter = clean_text(request.args.get("donor_avail"), 20)
        req_status_filter = clean_text(request.args.get("req_status"), 20)
        req_urgency_filter = clean_text(request.args.get("req_urgency"), 20)

        all_requests = current_store.list_requests()
        filtered_requests = current_store.list_requests(
            status_filter=req_status_filter if req_status_filter in REQUEST_STATUSES else None,
            urgency_filter=req_urgency_filter if req_urgency_filter in URGENCY_LEVELS else None,
        )
        all_donors = current_store.list_users(role="donor")
        filtered_donors = current_store.list_users(
            role="donor",
            blood_group=donor_bg_filter if donor_bg_filter in BLOOD_GROUPS else None,
            availability=donor_avail_filter if donor_avail_filter in AVAILABILITY_STATES else None,
        )
        all_recipients = current_store.list_users(role="recipient")
        all_donations = current_store.list_donations()
        all_pledges = current_store.list_pledges()

        inventory_map = {item["blood_group"]: item for item in inventory}
        low_stock_groups = [i for i in inventory if i["stock_level"] in ("critical", "warning")]

        return render_app_page(
            active_page="admin_dashboard",
            dashboard_role="admin",
            tab=tab,
            inventory=inventory,
            inventory_map=inventory_map,
            low_stock_groups=low_stock_groups,
            total_units=sum(int(i["units_available"]) for i in inventory),
            requests_list=filtered_requests,
            pending_requests_count=sum(1 for r in all_requests if r["status"] == "Pending"),
            donors=filtered_donors,
            all_donors=all_donors,
            available_donors_count=sum(1 for d in all_donors if d["availability"] == "Available"),
            recipients=all_recipients,
            donations=all_donations,
            pledges=all_pledges,
            notifications=notifications,
            filters={
                "donor_bg": donor_bg_filter,
                "donor_avail": donor_avail_filter,
                "req_status": req_status_filter,
                "req_urgency": req_urgency_filter,
            },
        )

    @app.route("/dashboard", methods=["GET"])
    @login_required
    def dashboard():
        user = g.current_user
        role = user["role"]
        requested_tab = clean_text(request.args.get("tab"), 30).lower()

        if role == "admin":
            return redirect(url_for("admin_dashboard", tab=requested_tab or "overview"))

        current_store = get_store()
        inventory = current_store.list_inventory()
        notifications = current_store.list_notifications(user["id"])

        if role == "donor":
            valid_tabs = {"overview", "requests", "donations", "notifications", "profile"}
            tab = requested_tab if requested_tab in valid_tabs else "overview"

            my_donations = current_store.list_donations(donor_id=user["id"])
            my_pledges = current_store.list_pledges(donor_id=user["id"])
            pledged_request_ids = {p["request_id"] for p in my_pledges}

            active_requests = [
                r
                for r in current_store.list_requests()
                if r["status"] in ("Pending", "Approved")
                and user["blood_group"] in COMPATIBLE_DONORS.get(r["blood_group"], ())
            ]

            return render_app_page(
                active_page="dashboard",
                dashboard_role="donor",
                tab=tab,
                inventory=inventory,
                donations=my_donations,
                pledges=my_pledges,
                pledged_request_ids=pledged_request_ids,
                compatible_requests=active_requests,
                notifications=notifications,
            )

        valid_tabs = {"overview", "requests", "notifications"}
        tab = requested_tab if requested_tab in valid_tabs else "overview"
        my_requests = current_store.list_requests(recipient_id=user["id"])
        return render_app_page(
            active_page="dashboard",
            dashboard_role="recipient",
            tab=tab,
            inventory=inventory,
            requests_list=my_requests,
            notifications=notifications,
        )

    # -----------------------------------------------------------------------
    # Donor Actions
    # -----------------------------------------------------------------------

    @app.route("/donor/availability", methods=["POST"])
    @role_required("donor")
    def update_donor_availability():
        user = g.current_user
        availability = clean_text(request.form.get("availability"), 20)
        blood_group = clean_text(request.form.get("blood_group") or user["blood_group"], 5)
        phone = clean_text(request.form.get("phone") or user["phone"], 25)
        city = clean_text(request.form.get("city") or user["city"], 80)

        if availability not in AVAILABILITY_STATES:
            flash("Select a valid availability state.", "error")
            return redirect(url_for("dashboard", tab="overview"))
        if not validate_blood_group(blood_group):
            flash("Select a valid blood group.", "error")
            return redirect(url_for("dashboard", tab="profile"))
        if not validate_phone(phone):
            flash("Enter a valid phone number.", "error")
            return redirect(url_for("dashboard", tab="profile"))
        if len(city) < 2:
            flash("Enter a valid city.", "error")
            return redirect(url_for("dashboard", tab="profile"))

        get_store().update_donor_profile(user["id"], availability, blood_group, phone, city)
        flash(f"Donor profile updated — Availability is now '{availability}'.", "success")
        next_tab = clean_text(request.form.get("next_tab"), 20) or "overview"
        return redirect(url_for("dashboard", tab=next_tab))

    @app.route("/donor/pledge/<req_id>", methods=["POST"])
    @role_required("donor")
    def pledge_donation(req_id: str):
        user = g.current_user
        current_store = get_store()
        target_req = current_store.get_request_by_id(clean_text(req_id, 40))
        if not target_req or target_req["status"] not in ("Pending", "Approved"):
            flash("This blood request is no longer accepting donor pledges.", "warning")
            return redirect(url_for("dashboard", tab="requests"))

        if user["blood_group"] not in COMPATIBLE_DONORS.get(target_req["blood_group"], ()):
            flash("Your blood group is not compatible with this request.", "error")
            return redirect(url_for("dashboard", tab="requests"))

        message = clean_text(request.form.get("message"), 240)
        ok, feedback = current_store.create_pledge(
            {
                "id": new_id("PLG"),
                "request_id": target_req["id"],
                "donor_id": user["id"],
                "donor_name": user["full_name"],
                "donor_blood_group": user["blood_group"],
                "donor_phone": user["phone"],
                "donor_city": user["city"],
                "message": message or "Available for immediate donation.",
                "created_at": utc_now_iso(),
            }
        )
        if ok:
            admins = current_store.list_users(role="admin")
            notify_users(
                admins,
                title=f"Donor Pledge for {target_req['blood_group']} Request",
                message=(
                    f"{user['full_name']} ({user['blood_group']}, {user['city']}) pledged to donate "
                    f"for request {target_req['id']} ({target_req['hospital_name']})."
                ),
                category="success",
            )
            flash(feedback, "success")
        else:
            flash(feedback, "warning")
        return redirect(url_for("dashboard", tab="requests"))

    @app.route("/donations/schedule", methods=["POST"])
    @role_required("donor")
    def schedule_donation():
        user = g.current_user
        units = validate_int_range(request.form.get("units_donated"), 1, 2)
        component_type = clean_text(request.form.get("component_type"), 40)
        donation_center = clean_text(request.form.get("donation_center"), 120)
        donation_date = clean_text(request.form.get("donation_date"), 20)
        notes = clean_text(request.form.get("notes"), 200)

        if units is None:
            flash("Donated units per session must be 1 or 2.", "error")
            return redirect(url_for("dashboard", tab="donations"))
        if component_type not in COMPONENT_TYPES:
            flash("Select a valid blood component type.", "error")
            return redirect(url_for("dashboard", tab="donations"))
        if len(donation_center) < 3:
            flash("Enter a valid donation center or hospital.", "error")
            return redirect(url_for("dashboard", tab="donations"))
        if not re.match(r"^\d{4}-\d{2}-\d{2}$", donation_date):
            flash("Provide a valid donation date (YYYY-MM-DD).", "error")
            return redirect(url_for("dashboard", tab="donations"))

        current_store = get_store()
        donation_id = new_id("DON")
        current_store.create_donation(
            {
                "id": donation_id,
                "donor_id": user["id"],
                "donor_name": user["full_name"],
                "donor_email": user["email"],
                "blood_group": user["blood_group"],
                "units_donated": units,
                "component_type": component_type,
                "donation_center": donation_center,
                "donation_date": donation_date,
                "status": "Scheduled",
                "verified_by": "",
                "notes": notes,
                "created_at": utc_now_iso(),
            },
            increment_stock=False,
        )
        admins = current_store.list_users(role="admin")
        notify_users(
            admins,
            title="New Scheduled Donation",
            message=f"{user['full_name']} ({user['blood_group']}) scheduled {units} unit(s) at {donation_center} on {donation_date}.",
            category="info",
        )
        flash(f"Donation {donation_id} scheduled. An administrator will verify it upon completion.", "success")
        return redirect(url_for("dashboard", tab="donations"))

    # -----------------------------------------------------------------------
    # Recipient Actions
    # -----------------------------------------------------------------------

    @app.route("/requests/create", methods=["POST"])
    @role_required("recipient")
    def create_blood_request():
        user = g.current_user
        hospital_name = clean_text(request.form.get("hospital_name"), 140)
        blood_group = clean_text(request.form.get("blood_group"), 5)
        units_requested = validate_int_range(request.form.get("units_requested"), 1, 20)
        urgency = clean_text(request.form.get("urgency"), 20)
        clinical_notes = clean_text(request.form.get("clinical_notes"), 300)

        if len(hospital_name) < 3:
            flash("Hospital or clinic name must be at least 3 characters.", "error")
            return redirect(url_for("dashboard", tab="requests"))
        if not validate_blood_group(blood_group):
            flash("Select a valid blood group.", "error")
            return redirect(url_for("dashboard", tab="requests"))
        if units_requested is None:
            flash("Units requested must be between 1 and 20.", "error")
            return redirect(url_for("dashboard", tab="requests"))
        if urgency not in URGENCY_LEVELS:
            flash("Select a valid urgency level.", "error")
            return redirect(url_for("dashboard", tab="requests"))

        current_store = get_store()
        req_id = new_id("REQ")
        now = utc_now_iso()
        current_store.create_request(
            {
                "id": req_id,
                "recipient_id": user["id"],
                "recipient_name": user["full_name"],
                "recipient_email": user["email"],
                "hospital_name": hospital_name,
                "blood_group": blood_group,
                "units_requested": units_requested,
                "urgency": urgency,
                "clinical_notes": clinical_notes,
                "created_at": now,
                "updated_at": now,
            }
        )

        admins = current_store.list_users(role="admin")
        notify_users(
            admins,
            title=f"{urgency} Blood Request ({blood_group})",
            message=(
                f"{user['full_name']} requested {units_requested} unit(s) of {blood_group} "
                f"for {hospital_name} [{req_id}]."
            ),
            category="urgent" if urgency in ("Urgent", "Critical") else "info",
        )

        if urgency in ("Urgent", "Critical"):
            compatible_groups = set(COMPATIBLE_DONORS.get(blood_group, ()))
            available_donors = [
                d
                for d in current_store.list_users(role="donor", availability="Available")
                if d.get("blood_group") in compatible_groups
            ]
            if available_donors:
                notify_users(
                    available_donors,
                    title=f"{urgency} Need for {blood_group} Blood",
                    message=(
                        f"{hospital_name} urgently needs {units_requested} unit(s) of {blood_group}. "
                        f"Check Urgent Requests in your dashboard to pledge."
                    ),
                    category="urgent",
                )

        flash(f"Blood request {req_id} submitted and queued for administrator review.", "success")
        return redirect(url_for("dashboard", tab="requests"))

    @app.route("/requests/<req_id>/cancel", methods=["POST"])
    @role_required("recipient")
    def cancel_blood_request(req_id: str):
        user = g.current_user
        current_store = get_store()
        target = current_store.get_request_by_id(clean_text(req_id, 40))
        if not target or target["recipient_id"] != user["id"]:
            abort(403, description="You can only cancel your own blood requests.")

        ok, msg, _ = current_store.update_request_status(
            target["id"], "Cancelled", user["full_name"], "Cancelled by recipient."
        )
        flash(msg, "info" if ok else "warning")
        return redirect(url_for("dashboard", tab="requests"))

    # -----------------------------------------------------------------------
    # Admin Actions: Inventory, Approvals, Donations, Broadcasts
    # -----------------------------------------------------------------------

    @app.route("/inventory/update", methods=["POST"])
    @role_required("admin")
    def update_inventory():
        blood_group = clean_text(request.form.get("blood_group"), 5)
        operation = clean_text(request.form.get("operation"), 15)
        units = validate_int_range(request.form.get("units"), 0, 5000)
        threshold = validate_int_range(request.form.get("minimum_threshold"), 1, 500)
        storage_location = clean_text(request.form.get("storage_location"), 80) or "Main Cold Vault"
        notes = clean_text(request.form.get("notes"), 160) or "Manual inventory adjustment"

        if not validate_blood_group(blood_group):
            flash("Select a valid blood group.", "error")
            return redirect(url_for("admin_dashboard", tab="inventory"))
        if operation not in ("add", "deduct", "set"):
            flash("Select a valid inventory operation.", "error")
            return redirect(url_for("admin_dashboard", tab="inventory"))
        if units is None or (operation in ("add", "deduct") and units < 1):
            flash("Units must be at least 1 for add/deduct, or 0–5000 for set.", "error")
            return redirect(url_for("admin_dashboard", tab="inventory"))
        if threshold is None:
            flash("Minimum threshold must be between 1 and 500.", "error")
            return redirect(url_for("admin_dashboard", tab="inventory"))

        ok, msg = get_store().update_inventory(
            blood_group=blood_group,
            operation=operation,
            units=units,
            minimum_threshold=threshold,
            storage_location=storage_location,
            updated_by=g.current_user["full_name"],
            notes=notes,
        )
        flash(msg, "success" if ok else "error")
        return redirect(url_for("admin_dashboard", tab="inventory"))

    @app.route("/requests/<req_id>/approve", methods=["POST"])
    @role_required("admin")
    def approve_request(req_id: str):
        decision_note = clean_text(request.form.get("decision_note"), 200)
        current_store = get_store()
        ok, msg, req_dict = current_store.approve_request_atomic(
            clean_text(req_id, 40), g.current_user["full_name"], decision_note
        )
        if ok and req_dict:
            recipient = current_store.get_user_by_id(req_dict["recipient_id"])
            if recipient:
                notify_users(
                    [recipient],
                    title=f"Blood Request {req_dict['id']} Approved",
                    message=(
                        f"{req_dict['units_requested']} unit(s) of {req_dict['blood_group']} approved "
                        f"for {req_dict['hospital_name']}. Note: {req_dict['decision_note']}"
                    ),
                    category="success",
                )
            flash(msg, "success")
        else:
            flash(msg, "error")
        return redirect(url_for("admin_dashboard", tab="requests"))

    @app.route("/requests/<req_id>/fulfill", methods=["POST"])
    @role_required("admin")
    def fulfill_request(req_id: str):
        decision_note = clean_text(request.form.get("decision_note"), 200) or "Units dispatched and fulfilled."
        current_store = get_store()
        ok, msg, req_dict = current_store.update_request_status(
            clean_text(req_id, 40), "Fulfilled", g.current_user["full_name"], decision_note
        )
        if ok and req_dict:
            recipient = current_store.get_user_by_id(req_dict["recipient_id"])
            if recipient:
                notify_users(
                    [recipient],
                    title=f"Blood Request {req_dict['id']} Fulfilled",
                    message=f"Units for {req_dict['hospital_name']} have been dispatched.",
                    category="success",
                )
            flash(msg, "success")
        else:
            flash(msg, "error")
        return redirect(url_for("admin_dashboard", tab="requests"))

    @app.route("/requests/<req_id>/reject", methods=["POST"])
    @role_required("admin")
    def reject_request(req_id: str):
        decision_note = clean_text(request.form.get("decision_note"), 200) or "Request declined by administrator."
        current_store = get_store()
        ok, msg, req_dict = current_store.update_request_status(
            clean_text(req_id, 40), "Rejected", g.current_user["full_name"], decision_note
        )
        if ok and req_dict:
            recipient = current_store.get_user_by_id(req_dict["recipient_id"])
            if recipient:
                notify_users(
                    [recipient],
                    title=f"Blood Request {req_dict['id']} Rejected",
                    message=f"Reason: {decision_note}",
                    category="warning",
                )
            flash(msg, "info")
        else:
            flash(msg, "error")
        return redirect(url_for("admin_dashboard", tab="requests"))

    @app.route("/donations/record", methods=["POST"])
    @role_required("admin")
    def record_donation():
        donor_id = clean_text(request.form.get("donor_id"), 40)
        units = validate_int_range(request.form.get("units_donated"), 1, 5)
        component_type = clean_text(request.form.get("component_type"), 40)
        donation_center = clean_text(request.form.get("donation_center"), 120) or "BloodBridge Central Clinic"
        donation_date = clean_text(request.form.get("donation_date"), 20) or datetime.now(timezone.utc).strftime(
            "%Y-%m-%d"
        )
        notes = clean_text(request.form.get("notes"), 200)

        current_store = get_store()
        donor = current_store.get_user_by_id(donor_id)
        if not donor or donor["role"] != "donor":
            flash("Select a valid registered donor.", "error")
            return redirect(url_for("admin_dashboard", tab="donations"))
        if units is None:
            flash("Units donated must be between 1 and 5.", "error")
            return redirect(url_for("admin_dashboard", tab="donations"))
        if component_type not in COMPONENT_TYPES:
            flash("Select a valid component type.", "error")
            return redirect(url_for("admin_dashboard", tab="donations"))
        if not re.match(r"^\d{4}-\d{2}-\d{2}$", donation_date):
            flash("Provide a valid donation date (YYYY-MM-DD).", "error")
            return redirect(url_for("admin_dashboard", tab="donations"))

        donation_id = new_id("DON")
        current_store.create_donation(
            {
                "id": donation_id,
                "donor_id": donor["id"],
                "donor_name": donor["full_name"],
                "donor_email": donor["email"],
                "blood_group": donor["blood_group"],
                "units_donated": units,
                "component_type": component_type,
                "donation_center": donation_center,
                "donation_date": donation_date,
                "status": "Completed",
                "verified_by": g.current_user["full_name"],
                "notes": notes,
                "created_at": utc_now_iso(),
            },
            increment_stock=True,
        )
        notify_users(
            [donor],
            title="Donation Recorded & Added to Inventory",
            message=(
                f"Thank you! Your {units} unit(s) of {donor['blood_group']} ({component_type}) "
                f"at {donation_center} have been verified ({donation_id})."
            ),
            category="success",
        )
        flash(f"Donation {donation_id} recorded and added to {donor['blood_group']} inventory.", "success")
        return redirect(url_for("admin_dashboard", tab="donations"))

    @app.route("/donations/<donation_id>/verify", methods=["POST"])
    @role_required("admin")
    def verify_donation(donation_id: str):
        current_store = get_store()
        ok, msg, donation = current_store.verify_donation(
            clean_text(donation_id, 40), g.current_user["full_name"]
        )
        if ok and donation:
            donor = current_store.get_user_by_id(donation["donor_id"])
            if donor:
                notify_users(
                    [donor],
                    title="Scheduled Donation Verified",
                    message=(
                        f"Your scheduled donation {donation['id']} ({donation['units_donated']} unit(s) of "
                        f"{donation['blood_group']}) is now verified and added to blood stock."
                    ),
                    category="success",
                )
            flash(msg, "success")
        else:
            flash(msg, "error")
        return redirect(url_for("admin_dashboard", tab="donations"))

    @app.route("/notifications/send", methods=["POST"])
    @role_required("admin")
    def send_broadcast_notification():
        audience = clean_text(request.form.get("audience"), 20)
        title = clean_text(request.form.get("title"), 100)
        message = clean_text(request.form.get("message"), 400)
        category = clean_text(request.form.get("category"), 20)

        if len(title) < 3 or len(message) < 5:
            flash("Provide both a notification title and message.", "error")
            return redirect(url_for("admin_dashboard", tab="notifications"))
        if category not in ("info", "urgent", "success", "warning"):
            category = "info"

        current_store = get_store()
        if audience == "donors":
            targets = current_store.list_users(role="donor")
        elif audience == "recipients":
            targets = current_store.list_users(role="recipient")
        elif audience == "all":
            targets = current_store.list_users()
        else:
            flash("Select a valid notification audience.", "error")
            return redirect(url_for("admin_dashboard", tab="notifications"))

        if not targets:
            flash("No registered users matched the selected audience.", "warning")
            return redirect(url_for("admin_dashboard", tab="notifications"))

        notify_users(targets, title=title, message=message, category=category)
        flash(f"Notification delivered to {len(targets)} account(s).", "success")
        return redirect(url_for("admin_dashboard", tab="notifications"))

    # -----------------------------------------------------------------------
    # Shared Notification Read Routes
    # -----------------------------------------------------------------------

    @app.route("/notifications/<notif_id>/read", methods=["POST"])
    @login_required
    def mark_notification_read(notif_id: str):
        get_store().mark_notification_read(clean_text(notif_id, 40), g.current_user["id"])
        dest = "admin_dashboard" if g.current_user["role"] == "admin" else "dashboard"
        return redirect(url_for(dest, tab="notifications"))

    @app.route("/notifications/read-all", methods=["POST"])
    @login_required
    def mark_all_notifications_read():
        get_store().mark_all_notifications_read(g.current_user["id"])
        flash("All notifications marked as read.", "info")
        dest = "admin_dashboard" if g.current_user["role"] == "admin" else "dashboard"
        return redirect(url_for(dest, tab="notifications"))

    # -----------------------------------------------------------------------
    # Error Handlers (Pure HTML, Zero JS)
    # -----------------------------------------------------------------------

    @app.errorhandler(400)
    @app.errorhandler(403)
    @app.errorhandler(404)
    @app.errorhandler(500)
    def handle_error(err):
        code = getattr(err, "code", 500)
        description = getattr(err, "description", "An unexpected error occurred.")
        return (
            render_app_page(
                active_page="error",
                error_code=code,
                error_message=description,
            ),
            code,
        )

    return app


app = create_app()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Run BloodBridge Flask server")
    parser.add_argument("--host", default="0.0.0.0")
    parser.add_argument("--port", type=int, default=int(os.environ.get("PORT", "3000")))
    args, _unknown = parser.parse_known_args()
    debug_mode = os.environ.get("FLASK_DEBUG", "false").lower() == "true"
    app.run(host=args.host, port=args.port, debug=debug_mode, use_reloader=False)
