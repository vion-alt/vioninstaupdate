import itertools, json, random, os, re, shutil, threading, time, traceback
from datetime import datetime, timezone

from instagrapi import Client
from instagrapi.exceptions import (TwoFactorRequired, LoginRequired, ClientForbiddenError, ClientThrottledError,
                                   RateLimitError, PleaseWaitFewMinutes, FeedbackRequired)
from instagrapi.types import DirectMessage

import config
import logs
import signup
from menu import IG_MENU, SEP
from webapi import WebClient, IosClient, BLOCK, extract_direct_thread, ACTION_DESC


class State:
    """Persistent settings (delay, attack texts, admins)."""

    def __init__(self):
        self.lock = threading.Lock()
        self.data = {"delay": config.DEFAULT_DELAY, "attacks": [], "tg_admins": [], "ig_admins": [], "tg_access": [], "chat_delays": {}, "deep_cool": [], "workers": config.SEND_WORKERS}
        if os.path.exists(config.STATE_FILE):
            try:
                self.data.update(json.load(open(config.STATE_FILE)))
            except Exception as ex:
                # never silently start empty (that would wipe every /access grant): keep the broken file
                print(f"WARNING: could not read {config.STATE_FILE}: {ex}")
                try:
                    shutil.copy(config.STATE_FILE, config.STATE_FILE + ".broken")
                except Exception:
                    pass

    def save(self):
        with self.lock:
            tmp = config.STATE_FILE + ".tmp"
            with open(tmp, "w") as f:           # write then rename, so a kill mid-write can't corrupt it
                json.dump(self.data, f, indent=2)
                f.flush()
                os.fsync(f.fileno())
            os.replace(tmp, config.STATE_FILE)

    def __getitem__(self, k):
        return self.data[k]

    def __setitem__(self, k, v):
        self.data[k] = v
        self.save()

    def set_delay(self, val):
        try:
            d = float(val)
            if d < config.MIN_DELAY:
                raise ValueError
        except ValueError:
            return "usage: setdelay <seconds> e.g. 0.1"
        self["delay"] = d
        return f"delay set to {d}s"

    def set_admin(self, key, user, add):
        u = norm(user)
        if add and (not u or u == "username"):
            return "give a real username, e.g. !add @someone"
        lst = [a for a in self.data.get(key, []) if norm(a) != u]
        if add:
            lst.append(u)
        self[key] = lst
        return f"@{u} is {'now' if add else 'no longer'} an admin"


def norm(u):
    return (u or "").strip().lstrip("@").lower()


ALL_ENGINES = []              # every live hosted account (used by !join)
HOSTED_PKS = set()             # Instagram ids of every account this bot hosts (any user)
HOST_CREATED = None            # set by main: host_created(tg_owner, username, sid) -> Engine


def fmt_ms(ms):
    """Latency with a traffic light: green under 300 ms, yellow under 800, red above, warning if no answer."""
    if ms is None:
        return "⚠️ no response"
    return f"{'🟢' if ms < 300 else '🟡' if ms < 800 else '🔴'} {ms} ms"


IG_COMMANDS = ("menu", "ping", "status", "stopall", "setdelay", "add", "dis", "swipe", "swipe1", "swipe2",
               "sreact", "react", "nclock", "nopfp", "nc", "attack", "kick", "addbots", "follow", "addmem", "kickbanned", "setworkers", "approve", "stopbot", "startbot", "create")
DENIED = "⚠️ Access denied. You can't use this bot or its commands, you're not superior enough to vion."
LIMIT_ERRORS = (ClientThrottledError, RateLimitError, PleaseWaitFewMinutes, FeedbackRequired, ClientForbiddenError)
DENIED_COOLDOWN = 600         # tell the same person "access denied" once per 10 min (shared by all accounts)
_CLAIM_LOCK = threading.Lock()
_DENIED_AT = {}               # (thread_id, user_pk) -> last denial time, shared across every hosted account
_ADDING = set()               # chats where !addbots is running right now
_MENU_CLAIMED = {}            # (thread_id, message_id) -> time; first account to claim answers the !menu


_SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")


class Tally:
    """Counts messages sent by one swipe/attack so each one ends with a small number (₁ ₂ ... ₁₁₂)."""
    def __init__(self):
        self.n = 0
        self.lock = threading.Lock()

    def take(self):
        with self.lock:
            self.n += 1
            return "₍" + str(self.n).translate(_SUB) + "₎"

    def undo(self):
        with self.lock:
            self.n = max(0, self.n - 1)


def apply_workers(state, val):
    """Set the number of parallel senders for every hosted account (1-10, default 3)."""
    try:
        n = int(val)
    except (TypeError, ValueError):
        return f"workers: {state.data.get('workers', config.SEND_WORKERS)}. usage: setworkers <1-10>"
    if not 1 <= n <= 10:
        return "workers must be between 1 and 10"
    state["workers"] = n
    for e in list(ALL_ENGINES):
        if e.cl:
            e.set_workers(n)
    return f"workers set to {n} for every hosted account"


def claim_menu(tid, mid):
    """True for exactly one hosted account per !menu message, so a group with several accounts gets one menu."""
    now = time.time()
    with _CLAIM_LOCK:
        for k in [k for k, t in _MENU_CLAIMED.items() if now - t > 300]:
            del _MENU_CLAIMED[k]
        if (tid, mid) in _MENU_CLAIMED:
            return False
        _MENU_CLAIMED[(tid, mid)] = now
        return True

STOP_KINDS = ("swipe", "swipe1", "swipe2", "attack", "nclock", "nopfp", "nc", "sreact", "react", "create")
NC_HEARTS = ("🤍", "🩷", "🩶", "🖤")


class Engine:
    def __init__(self, notify, state):
        self._notify = notify         # notify(text) -> sends a Telegram message to the owner
        self.state = state            # shared settings (delay, attack texts, admins)
        self.dir = None               # this account's folder (session + creds)
        self.cl = None
        self.sid = None               # sessionid, kept for the web surface
        self.web = None               # web-surface client, built on demand
        self.surface = "app"          # "app" (Android) or "web"; see webapi.py
        self.proxy = None             # optional proxy URL for this account (both surfaces)
        self._surf_lock = threading.Lock()
        self._web_since = 0.0
        self.backoff = 0.0            # current pause between inbox checks while limited
        self.limit_at = 0.0           # when the last limit happened
        self.username = None
        self.owner_pk = None
        self.tg_owner = config.OWNER_ID   # Telegram user id that hosts/controls this account
        self.on_dead = None           # callback(engine) when Instagram logs the session out
        self.api = threading.RLock()  # instagrapi client is not thread-safe
        self.tasks = {}               # key -> Event
        self.task_defs = {}           # key -> (fn, workers, tid): lets a paused task be started again
        self.paused = None            # snapshot taken by /stop, restored by /start
        self.nclocks = {}             # thread_id -> title
        self.create_drafts = {}       # "ig:owner:chat:user" -> {"step", "fields"} for the guided !create
        self.create_prompts = {}      # same key -> ids of OUR question messages (only replies to these count)
        self.pfplocks = {}            # thread_id -> {"path": saved photo file, "ts": last restore time}
        self.tallies = {}             # (kind, thread_id[, user_pk]) -> Tally for swipe1/swipe2 replies
        self.swipe1 = {}              # (thread_id, user_pk) -> text
        self.denied_at = {}           # (thread_id, user_pk) -> last time we told them no
        self.swipe2 = {}              # thread_id -> text (reply to every new message from anyone)
        self.sreact = {}              # thread_id -> emoji (react to every new message sent by this account)
        self.react = {}               # (thread_id, user_pk) -> emoji (react to every new message from that person)
        self.latest = {}              # (thread_id, user_pk) -> newest DirectMessage
        self.seen = set()
        self.start_ts = time.time()
        self.poller = None
        self.last_rtt = 0
        self.started = time.time()
        self.poll_gen = 0

    def notify(self, text):
        self._notify(f"@{self.username}: {text}" if self.username else text)
        self.log(text, "⚠️")

    def log(self, text, icon="ℹ️"):
        """Send to the log bot: the owner always, plus the Telegram user who hosts this account."""
        logs.log(f"📡 @{self.username or '?'}\n{text}", self.tg_owner, icon)

    # ------------------------------------------------------------ surfaces
    def _cl(self):
        return self.web if self.surface == "web" else self.cl

    def _web_ok(self):
        return config.WEB_SURFACE and bool(self.sid)

    def _switch_surface(self, to=None, err=None):
        """Move between the app and the web surface. Both are blocked only in the worst case."""
        if to is None and self.surface == "web" and getattr(self.web, "KIND", "web") == "web" and config.IOS_SURFACE and self.sid:
            to = "ios"                       # the web surface is blocked too: try the iPhone identity before going back
        target = to or ("app" if self.surface == "web" else "web")
        if target in ("web", "ios") and not self._web_ok():
            return
        with self._surf_lock:
            if target == "ios":
                self.surface = "web"
                self.web = IosClient(self.sid, self.owner_pk, proxy=self.proxy)
                self._web_since = time.time()
            else:
                if self.surface == target:
                    return
                self.surface = target
                self._web_since = time.time() if target == "web" else 0.0
                if target == "web" and (self.web is None or getattr(self.web, "KIND", "web") != "web"):
                    self.web = WebClient(self.sid, self.owner_pk, proxy=self.proxy)
        why = type(err).__name__ if err else "1404006"
        if target == "web":
            self.notify(f"🔀 Instagram blocked the app server ({why}). "
                        f"Switched to the web server and carrying on. Use /cool @{self.username} if you want to put it to sleep, or leave it running.")
        elif target == "ios":
            self.notify(f"🔀 The web server is blocked too ({why}). Switched to the iPhone server and carrying on. "
                        f"Use /cool @{self.username} if you want to put it to sleep, or leave it running.")
        else:
            self.notify("🔀 App server works again. Switched back from the web/iPhone server.")

    def _pr(self, endpoint, **kw):
        """private_request on the current surface, switching surfaces once on a DM block."""
        if self.surface == "web":
            return self.web.private_request(endpoint, **kw)
        try:
            with self.api:
                return self.cl.private_request(endpoint, **kw)
        except BLOCK as e:
            self._note_limit(e)
            if not self._web_ok():
                raise
            self._switch_surface("web", e)
            return self.web.private_request(endpoint, **kw)

    # ------------------------------------------------------------ limits
    def _note_limit(self, err):
        """A limit happened: never stop, just widen the pause between inbox checks and log it."""
        self.limit_at = time.time()
        self.backoff = min(max(self.backoff * 2, 2.0), config.MAX_BACKOFF)
        self.log(f"Instagram limited a request ({type(err).__name__}); still working, "
                 f"next inbox check in {self.backoff:.0f}s", "⚠️")

    def _sleep_poll(self):
        """Idle accounts poll slowly (fewer requests, fewer limits); busy ones stay quick unless limited."""
        busy = bool(self.tasks) or bool(self.swipe1) or bool(self.swipe2) or bool(self.nclocks)
        base = config.POLL_INTERVAL if busy else config.POLL_IDLE
        time.sleep(max(base, self.backoff))

    # ------------------------------------------------------------ login
    @property
    def logged_in(self):
        return self.cl is not None and self.owner_pk is not None

    def _session_client(self, sessionid, settings=None):
        """Build a client from the sessionid cookie without the library's fragile profile lookup."""
        sid = sessionid.strip().strip('"\'')
        m = re.match(r"^\d+", sid)
        if len(sid) < 30 or not m:
            raise RuntimeError("That doesn't look like a sessionid (it starts with digits then %3A).")
        cl = Client(proxy=self.proxy)
        if settings:
            cl.load_settings(settings)
        cl.settings["cookies"] = {"sessionid": sid}
        cl.init()
        pk = m.group()
        cl.authorization_data = {"ds_user_id": pk, "sessionid": sid, "should_use_header_over_cookies": True}
        cl.private.cookies.set("ds_user_id", pk)
        cl.private.headers.update(cl.base_headers)
        cl.private.headers.update({"Authorization": cl.authorization})
        blocked = False
        try:                      # prove the session works (this is the call the bot depends on)
            cl.direct_threads(amount=1, thread_message_limit=1)
        except ClientForbiddenError:
            # Session is valid but the DM inbox is action-blocked: keep the login and run on the
            # web surface, which is metered separately.
            blocked = True
        except LoginRequired:
            raise RuntimeError("Instagram says this session is not valid (expired, logged out, or "
                               "revoked). In the browser, log in again and copy a fresh sessionid.")
        try:
            cl.username = cl.user_info_v1(int(pk)).username
        except Exception:
            cl.username = f"id{pk}"
        return cl, sid, blocked

    def _save(self, cl, sid):
        self.dir = os.path.join(config.ACCOUNTS_DIR, str(cl.user_id))
        os.makedirs(self.dir, exist_ok=True)
        cl.dump_settings(os.path.join(self.dir, "session.json"))
        creds = os.path.join(self.dir, "creds.json")
        json.dump({"username": cl.username, "sessionid": sid, "tg_owner": self.tg_owner,
                   "proxy": self.proxy}, open(creds, "w"))
        os.chmod(creds, 0o600)

    def login_session(self, sessionid):
        cl, sid, blocked = self._session_client(sessionid)
        self._save(cl, sid)
        self._attach(cl, cl.username, sid)
        if blocked:
            self._switch_surface("web", ClientForbiddenError("1404006 at login"))
            self._probe_web()

    def _probe_web(self):
        """After a login that had to start on the web surface, check the web surface really works and say so."""
        try:
            self.web.inbox(limit=1, msgs=1)
            self.notify("✅ Web server check passed: this account can read and send DMs on the web server.")
        except Exception as ex:
            self.notify(f"❌ Web server check failed too ({type(ex).__name__}: {str(ex)[:120]}). "
                        f"Instagram is limiting this account/IP on both servers. Fixes: use a residential proxy "
                        f"(proxies.txt), log in again with a fresh sessionid from a browser session, or wait a few hours.")

    def restore(self, path):
        """Re-login on restart from an account folder (creds.json + session.json)."""
        creds = json.load(open(os.path.join(path, "creds.json")))
        self.tg_owner = creds.get("tg_owner", config.OWNER_ID)
        self.proxy = creds.get("proxy")
        sess = os.path.join(path, "session.json")
        cl, sid, blocked = self._session_client(creds["sessionid"], sess if os.path.exists(sess) else None)
        self._save(cl, sid)
        self._attach(cl, cl.username, sid)
        if blocked:
            self._switch_surface("web", ClientForbiddenError("1404006 at restore"))

    @staticmethod
    def _clone(cl):
        c2 = Client(settings=cl.get_settings(), proxy=cl.proxy)
        c2.request_timeout = 0
        c2.authorization_data = dict(cl.authorization_data)
        c2.private.cookies.set("ds_user_id", str(cl.user_id))
        c2.private.headers.update(c2.base_headers)
        c2.private.headers.update({"Authorization": c2.authorization})
        c2.username = cl.username
        return c2

    def _attach(self, cl, username, sid=None):
        self.stopall()
        # Separate connections: one for polling/admin calls, several for sending, so a slow
        # inbox poll never blocks a send and sends run in parallel.
        self.cl, self.username = self._clone(cl), username
        self.sid = sid or self.sid
        self._base = cl
        self.senders = [(self._clone(cl), threading.Lock()) for _ in range(self.state.data.get("workers", config.SEND_WORKERS))]
        self._rr = itertools.count()
        self.ping_cl = self._clone(cl)       # dedicated connection so ping never queues behind polling/sending
        self.ping_lock = threading.Lock()
        self.owner_pk = str(cl.user_id)
        self.web = None
        self.surface = "app"
        self._web_since = 0.0
        self.backoff = 0.0
        HOSTED_PKS.add(self.owner_pk)
        if self not in ALL_ENGINES:
            ALL_ENGINES.append(self)
        self.seen.clear()
        self.start_ts = time.time()
        self.started = time.time()
        self.poll_gen += 1
        self.poller = threading.Thread(target=self._poll, args=(self.poll_gen,), daemon=True)
        self.poller.start()

    def logout(self):
        self.stopall()
        self.poll_gen += 1
        if self.dir and os.path.isdir(self.dir):
            shutil.rmtree(self.dir, ignore_errors=True)
        HOSTED_PKS.discard(self.owner_pk)
        if self in ALL_ENGINES:
            ALL_ENGINES.remove(self)
        self.cl = self.owner_pk = None
        self.web = None

    # ------------------------------------------------------------ helpers
    def delay(self, tid=None):
        """Reply delay: this chat's own setting (from !setdelay) if any, else the global default."""
        per = self.state.data.get("chat_delays", {}).get(f"{self.owner_pk}:{tid}")
        return float(per if per is not None else self.state["delay"])

    def set_chat_delay(self, tid, val):
        key = f"{self.owner_pk}:{tid}"
        cd = dict(self.state.data.get("chat_delays", {}))
        if str(val).lower() in ("reset", "default"):
            cd.pop(key, None)
            self.state["chat_delays"] = cd
            return f"this chat now uses the default delay ({self.state['delay']}s)"
        try:
            d = float(val)
            if d < config.MIN_DELAY:
                raise ValueError
        except ValueError:
            return "usage: !setdelay <seconds> (this chat only) or !setdelay reset"
        cd[key] = d
        self.state["chat_delays"] = cd
        return f"delay for this chat set to {d}s"

    def fast_threads(self, limit=4, msgs=5):
        """Small inbox request (the library's default asks for 20 threads and takes ~4s)."""
        cl = self.cl
        params = {
            **cl._direct_request_tracking_params(),
            "visual_message_return_type": "unseen",
            "thread_message_limit": msgs,
            "persistentBadging": "true",
            "limit": limit,
            "is_prefetching": "false",
            "fetch_reason": "initial_snapshot",
            "include_old_mrs": "false",
            "no_pending_badge": "true",
            "push_disabled": cl._bool_to_ig_string(cl.push_disabled),
        }
        res = cl.private_request("direct_v2/inbox/", params=params)
        return [extract_direct_thread(t) for t in res.get("inbox", {}).get("threads", [])]

    def ping(self):
        if not self.logged_in:
            return None
        if self.surface == "web":
            return self.web.ping()
        with self.ping_lock:                 # own client: independent of the poller's lock and connection
            cl = self.ping_cl
            try:
                cl.private_request("direct_v2/get_presence/")   # warm-up: reuses/open the connection
            except Exception:
                pass
            t = time.perf_counter()
            cl.private_request("direct_v2/get_presence/")
            return round((time.perf_counter() - t) * 1000)

    @staticmethod
    def _chunks(text, limit=900):
        sep = SEP if SEP in text else "\n\n"
        out, cur = [], ""
        for block in text.split(sep):
            if cur and len(cur) + len(block) + len(sep) > limit:
                out.append(cur)
                cur = block
            else:
                cur = f"{cur}{sep}{block}" if cur else block
            while len(cur) > limit:
                out.append(cur[:limit])
                cur = cur[limit:]
        if cur:
            out.append(cur)
        return out

    # ------------------------------------------------------------ deep sleep (manual only)
    @property
    def cooling(self):
        return self.deep_cooled

    @property
    def deep_cooled(self):
        """Manual deep sleep (/cool): no polling, no sending, until /dcool. Survives restarts."""
        return str(self.owner_pk) in self.state.data.get("deep_cool", [])

    def set_deep_cool(self, on):
        pk = str(self.owner_pk)
        cur = [x for x in self.state.data.get("deep_cool", []) if x != pk]
        if on:
            cur.append(pk)
        self.state["deep_cool"] = cur
        if on:
            self.stopall()
        else:
            self.backoff = 0.0

    def send(self, thread_id, text, reply_to=None, cancelled=None, tally=None, autodelete=0):
        """cancelled() is checked again right before the request goes out (after waiting for a free
        connection), so a stop command drops everything still queued instead of letting it send.
        autodelete=N removes the sent message again after N seconds (used for command answers)."""
        sent = None
        for part in (self._chunks(text) if len(text) > 900 else [text]):
            if part[:1] in ("!", "-"):
                # The account's own messages are read back by the poller. A message that starts with
                # ! or - (menu pieces like "!add @username") would be run as a command, so put an
                # invisible character in front.
                part = "\u200b" + part
            if cancelled and cancelled() or self.deep_cooled:
                return sent
            snd = self.senders
            cl, lk = snd[next(self._rr) % len(snd)]
            with lk:
                if cancelled and cancelled():
                    return sent
                tag = tally.take() if tally else None
                try:
                    sent = self._send_once(part + (tag or ""), thread_id, reply_to)
                except LIMIT_ERRORS as e:
                    if tally:
                        tally.undo()
                    self._note_limit(e)
                    return sent
                except Exception:
                    if tally:
                        tally.undo()
                    raise
            if autodelete and sent is not None and getattr(sent, "id", None):
                self.delete_later(thread_id, sent.id, autodelete)
        return sent

    def _send_once(self, text, thread_id, reply_to):
        """Send on the current surface; on a block hop to the other surface and retry a few times.
        Raises the last limit error only when every try failed."""
        last = None
        for attempt in range(config.SEND_RETRIES):
            if attempt:
                time.sleep(min(2 ** attempt, 8))
            try:
                if self.surface == "web":
                    return self.web.direct_send(text, thread_ids=[int(thread_id)], reply_to_message=reply_to)
                try:
                    return self.cl.direct_send(text, thread_ids=[int(thread_id)], reply_to_message=reply_to)
                except BLOCK as e:
                    self._note_limit(e)
                    if not self._web_ok():
                        raise
                    self._switch_surface("web", e)
                    return self.web.direct_send(text, thread_ids=[int(thread_id)], reply_to_message=reply_to)
            except BLOCK as e:
                last = e
                self._note_limit(e)
                self._switch_surface()
        raise last

    def delete_later(self, thread_id, message_id, secs):
        """Unsend one of THIS account's own messages after `secs` seconds. Never raises; skipped in deep sleep."""
        def go():
            time.sleep(secs)
            if self.deep_cooled:
                return
            try:
                if self.surface == "web":
                    self.web.direct_message_delete(int(thread_id), message_id)
                else:
                    snd = self.senders
                    cl, lk = snd[next(self._rr) % len(snd)]
                    with lk:
                        cl.direct_message_delete(int(thread_id), message_id)
            except Exception as e:
                self.log(f"auto-delete failed: {type(e).__name__}: {str(e)[:120]}", "⚠️")
        threading.Thread(target=go, daemon=True).start()

    def ping_text(self):
        try:
            ms = self.ping()
        except Exception as ex:
            ms = None
            why = f" ({type(ex).__name__}: {str(ex)[:80]})"
        else:
            why = ""
        return f"『 🏓 𝗣𝗢𝗡𝗚 』\n━━━━━━━━━━━━\n➤ 📡 @{self.username}: {fmt_ms(ms)}{why}"

    def task_counts(self, tid=None):
        """What is running, as (label, count) pairs. tid=None counts every chat, otherwise just that chat."""
        def here(k):
            return tid is None or k == tid
        c = {
            "swipe": sum(1 for k in self.tasks if k[0] == "swipe" and here(k[1])),
            "attack": sum(1 for k in self.tasks if k[0] == "attack" and here(k[1])),
            "swipe1": sum(1 for k in self.swipe1 if here(k[0])),
            "swipe2": sum(1 for k in self.swipe2 if here(k)),
            "sreact": sum(1 for k in self.sreact if here(k)),
            "react": sum(1 for k in self.react if here(k[0])),
            "nclock": sum(1 for k in self.nclocks if here(k)),
            "nopfp": sum(1 for k in self.pfplocks if here(k)),
            "nc": sum(1 for k in self.tasks if k[0] == "nc" and here(k[1])),
        }
        return [(n, v) for n, v in c.items() if v]

    def tasks_line(self, tid=None):
        t = self.task_counts(tid)
        return ", ".join(f"{n} ×{v}" for n, v in t) if t else "none running"

    def uptime_text(self):
        h, r = divmod(int(time.time() - self.started), 3600)
        return f"{h}h {r // 60}m"

    def status_text(self, tid=None, ms=...):
        """Block for one hosted account: ping, uptime, delay and what is running (this chat and overall)."""
        if not self.logged_in:
            return f"➤ 📡 @{self.username}: not logged in"
        if ms is ...:
            try:
                ms = self.ping()
            except Exception:
                ms = None
        if self.deep_cooled:
            ms = None
        out = (f"➤ 📡 @{self.username}: " + ("🧊 deep sleep (/dcool to wake)" if self.deep_cooled else fmt_ms(ms)) + "\n"
               f"    ⏱ Uptime {self.uptime_text()} · Delay {self.delay(tid)}s"
               + (" · 🔀 web surface" if self.surface == "web" else "")
               + (f" · ⏳ slowed to {self.backoff:.0f}s" if self.backoff else ""))
        if tid is not None:
            out += f"\n    ▸ This chat: {self.tasks_line(tid)}"
        out += f"\n    ▸ All chats: {self.tasks_line()}"
        if self.paused:
            out += f"\n    ⏸ Paused ({self._snap_count(self.paused)}): !startbot or /startbot @{self.username} resumes"
        return out

    def running(self):
        return {
            "tasks": [k for k in self.tasks],
            "nclocks": len(self.nclocks),
            "pfplocks": len(self.pfplocks),
            "swipe1": len(self.swipe1),
            "swipe2": len(self.swipe2),
        }

    STATE_DICTS = ("nclocks", "pfplocks", "swipe1", "swipe2", "sreact", "react")

    def _snapshot(self):
        snap = {"defs": dict(self.task_defs)}
        for name in self.STATE_DICTS:
            snap[name] = dict(getattr(self, name))
        return snap

    @staticmethod
    def _snap_count(snap):
        return len(snap["defs"]) + sum(len(snap[n]) for n in Engine.STATE_DICTS)

    def pause(self):
        """/stop: stop this account's tasks but remember them, so /start can run the same ones again."""
        snap = self._snapshot()
        if self.paused:                                   # pausing twice keeps what was already paused
            snap["defs"] = {**self.paused["defs"], **snap["defs"]}
            for name in self.STATE_DICTS:
                snap[name] = {**self.paused[name], **snap[name]}
        self.stopall(forget=False)
        self.paused = snap if self._snap_count(snap) else None
        return self._snap_count(snap)

    def resume(self, attr="paused"):
        snap = getattr(self, attr)
        setattr(self, attr, None)
        if not snap or self.deep_cooled:
            return 0
        for name in self.STATE_DICTS:
            getattr(self, name).update(snap[name])
        for key, (fn, workers, tid) in snap["defs"].items():
            self._start(key, fn, workers, tid)
        return self._snap_count(snap)

    def stopall(self, forget=True):
        n = len(self.tasks) + len(self.nclocks) + len(self.pfplocks) + len(self.swipe1) + len(self.swipe2) + len(self.sreact) + len(self.react)
        if forget:                                        # an explicit stop also drops anything /start could bring back
            self.paused = None
        for ev in list(self.tasks.values()):
            ev.set()
        self.tasks.clear()
        self.task_defs.clear()
        self.nclocks.clear()
        self.pfplocks.clear()
        self.swipe1.clear()
        self.swipe2.clear()
        self.sreact.clear()
        self.react.clear()
        return n

    def stopchat(self, tid, kind=None, uid=None):
        """Stop running commands in ONE chat only. kind: swipe/swipe1/attack/nclock (None = all of them)."""
        n = 0
        for key in list(self.tasks):
            k, ktid = key[0], key[1]
            if ktid != tid or kind not in (None, k):
                continue
            if uid is not None and not (k in ("attack", "swipe1") and key[2] == uid):
                continue
            self.tasks.pop(key).set()
            self.task_defs.pop(key, None)
            n += 1
        if kind in (None, "swipe1"):
            for key in list(self.swipe1):
                if key[0] == tid and uid in (None, key[1]):
                    del self.swipe1[key]
                    n += 1
        if kind in (None, "react"):
            for key in list(self.react):
                if key[0] == tid and uid in (None, key[1]):
                    del self.react[key]
                    n += 1
        if kind in (None, "sreact") and uid is None and self.sreact.pop(tid, None) is not None:
            n += 1
        if kind in (None, "swipe2") and uid is None and self.swipe2.pop(tid, None) is not None:
            n += 1
        if kind in (None, "nclock") and uid is None and self.nclocks.pop(tid, None) is not None:
            n += 1
        if kind in (None, "nopfp") and uid is None and self.pfplocks.pop(tid, None) is not None:
            n += 1
        return n

    def _start(self, key, fn, workers=None, tid=None):
        if key in self.tasks:
            self.tasks[key].set()
        ev = threading.Event()
        self.tasks[key] = ev
        self.task_defs[key] = (fn, workers, tid)
        n = workers or max(1, min(10, int(self.state.data.get("workers", config.SEND_WORKERS))))   # follows /setworkers
        alive = [n]

        def run():
            try:
                fn(ev)
            except Exception as e:
                if not ev.is_set():
                    self.notify(f"Task {key} stopped on error: {e}")
                ev.set()
            finally:
                alive[0] -= 1
                if alive[0] == 0 and self.tasks.get(key) is ev:
                    self.tasks.pop(key, None)
                    self.task_defs.pop(key, None)
        # Workers must not fire in the same instant: worker i starts i/n of one delay later (plus a little
        # random jitter), so requests are spread evenly across the delay, never exactly together.
        base = self.account_offset()          # several hosted accounts: each starts ACCOUNT_GAP after the previous one
        slot = config.WORKER_GAP
        for i in range(n):
            off = base + i * slot + random.uniform(0, slot * 0.3)
            threading.Thread(target=lambda off=off: (ev.wait(off), run()), daemon=True).start()

    # ------------------------------------------------------------ polling
    def _inbox(self):
        """Inbox on the current surface, hopping to the web surface if the app one is blocked."""
        if self.surface == "web":
            try:
                return self.web.inbox()
            except BLOCK as e:
                self._note_limit(e)
                self._switch_surface(None, e)         # web -> iPhone, or back to the app
                if self.surface == "web":
                    return self.web.inbox()
                with self.api:
                    return self.fast_threads()
        try:
            with self.api:
                return self.fast_threads()
        except BLOCK as e:
            self._note_limit(e)
            if not self._web_ok():
                raise
            self._switch_surface("web", e)
            return self.web.inbox()

    def _poll(self, gen):
        bad = 0
        # Spread accounts out so they don't all hit the CPU/network at the same instant.
        time.sleep(random.uniform(0, 1.0))
        while gen == self.poll_gen:
            if self.deep_cooled:
                time.sleep(2)
                continue
            try:
                # while on the web surface, quietly retry the app surface now and then and go back if it works
                if self.surface == "web" and time.time() - self._web_since > config.WEB_PROBE_SECS:
                    try:
                        with self.api:
                            self.fast_threads()
                        self._switch_surface("app")
                    except Exception:
                        self._web_since = time.time()
                t0 = time.perf_counter()
                threads = self._inbox()
                self.last_rtt = round((time.perf_counter() - t0) * 1000)
                bad = 0
                self.backoff = max(0.0, self.backoff * 0.6)     # limits easing off
                for th in threads:
                    self._thread(th)
            except (ClientThrottledError, RateLimitError, PleaseWaitFewMinutes, ClientForbiddenError) as e:
                if gen == self.poll_gen:
                    self._note_limit(e)                          # no sleep-and-stop: just poll slower
            except LoginRequired:
                bad += 1
                if bad >= 3 and gen == self.poll_gen:   # session really logged out by Instagram
                    name = self.username
                    self.logout()                       # stops tasks, deletes saved session files
                    self.notify(f"@{name} was logged out by Instagram. It has been removed; use /login to add it again.")
                    if self.on_dead:
                        self.on_dead(self)
                    return
                time.sleep(5)
            except Exception as e:
                traceback.print_exc()
                self.log(f"poll error: {type(e).__name__}: {e}", "❌")
                time.sleep(5)
            self._sleep_poll()

    def _thread(self, th):
        tid = th.id
        msgs = sorted(th.messages, key=lambda m: m.timestamp.timestamp())
        users = {str(u.pk): u.username for u in th.users}
        for m in msgs:
            if m.user_id:
                self.latest[(tid, str(m.user_id))] = m
        new = [m for m in msgs if m.id not in self.seen]
        for m in msgs:
            self.seen.add(m.id)
        # name lock: react to changes only
        want = self.nclocks.get(tid)
        if want is not None and th.thread_title != want:
            try:
                self._title(tid, want)
            except Exception as e:
                self.notify(f"Name lock failed: {e}")
        for m in new:
            if m.timestamp.timestamp() < self.start_ts - 2:
                continue
            if tid in self.pfplocks and (str(m.id) in ACTION_DESC or self._is_photo_change(m)):
                hit = self._is_photo_change(m)
                self.log(f"nopfp saw event in chat {tid}: type={m.item_type} text={ACTION_DESC.get(str(m.id))!r} "
                         f"-> {'photo change' if hit else 'ignored'}", "🖼")
                if hit:
                    self._remove_photo(tid)
            self._message(th, m, users)

    NON_MESSAGE_TYPES = ("action_log", "reaction", "reactions", "reaction_log", "thread_title_updated",
                         "thread_image", "video_call_event", "live_viewer_invite", "folder")

    PHOTO_WORDS = ("photo", "picture", "pic ", "image", "icon", "avatar")

    @staticmethod
    def _is_photo_change(m):
        """True when this system event says someone changed the group photo."""
        t = (getattr(m, "item_type", None) or "").lower()
        if "thread_image" in t or "photo" in t or "avatar" in t:
            return True
        desc = (ACTION_DESC.get(str(m.id)) or "").lower() + " "
        return any(w in desc for w in Engine.PHOTO_WORDS)

    @staticmethod
    def _find_image_url(obj):
        """Look through the raw thread data for the group photo URL (key names are a best guess)."""
        if isinstance(obj, dict):
            for k, v in obj.items():
                if k in ("thread_image", "image", "image_url", "group_image") or k.endswith("_image_url"):
                    if isinstance(v, str) and v.startswith("http"):
                        return v
                    if isinstance(v, dict):
                        u = v.get("url") or (v.get("image_versions2", {}).get("candidates") or [{}])[0].get("url")
                        if u:
                            return u
                u = Engine._find_image_url(v)
                if u:
                    return u
        elif isinstance(obj, list):
            for v in obj:
                u = Engine._find_image_url(v)
                if u:
                    return u
        return None

    REMOVE_ENDPOINTS = ("remove_thread_image", "remove_image", "update_thread_image")

    def _remove_photo(self, tid, force=False):
        """Take the group photo off again (!nopfp). Tries the known endpoints and remembers the one that works.
        Returns (True, "") or (False, why)."""
        info = self.pfplocks.get(tid)
        if not info or (not force and time.time() - info["ts"] < 5):        # ignore the event our own removal causes
            return False, "skipped"
        info["ts"] = time.time()
        order = list(self.REMOVE_ENDPOINTS)
        if getattr(self, "_rm_ep", None) in order:
            order.remove(self._rm_ep)
            order.insert(0, self._rm_ep)
        errs = []
        for ep in order:
            try:
                data = {"_uuid": self.cl.uuid}
                if ep == "update_thread_image":
                    data["upload_id"] = ""
                res = self._pr(f"direct_v2/threads/{tid}/{ep}/", data=data)
                if res.get("status") == "ok":
                    self._rm_ep = ep
                    self.log(f"group photo removed in chat {tid}", "🖼")
                    return True, ""
                errs.append(f"{ep}: {str(res)[:80]}")
            except Exception as e:
                errs.append(f"{ep}: {type(e).__name__} {str(e)[:80]}")
        self.log(f"nopfp could not remove the photo in chat {tid}\n" + "\n".join(errs), "❌")
        return False, "; ".join(errs)

    @classmethod
    def _is_event(cls, m):
        """True for system events (someone reacted, left, was added, renamed the chat), not real messages."""
        t = (getattr(m, "item_type", None) or "").lower()
        if t in cls.NON_MESSAGE_TYPES or t.endswith("_log") or "reaction" in t:
            return True
        return bool(getattr(m, "action_log", None))

    def account_offset(self):
        """This account's place among the hosted accounts, as a small delay, so accounts never fire together."""
        try:
            return ALL_ENGINES.index(self) * config.ACCOUNT_GAP
        except ValueError:
            return 0.0

    def set_workers(self, n):
        """Resize this account's pool of parallel senders (applies immediately)."""
        cur = self.senders
        if n <= len(cur):
            self.senders = cur[:n]
        else:
            self.senders = cur + [(self._clone(self._base), threading.Lock()) for _ in range(n - len(cur))]

    def _title(self, tid, title):
        if self.surface == "web":
            return self.web.direct_thread_update_title(int(tid), title)
        with self.api:
            return self.cl.direct_thread_update_title(int(tid), title)

    def follow_user(self, username):
        if self.surface == "web":
            pk = self.web.user_id_from_username(username)
            if not self.web.user_follow(pk):
                raise RuntimeError("Instagram refused the follow")
            return
        with self.api:
            pk = self.cl.user_id_from_username(username)
            if not self.cl.user_follow(pk):
                raise RuntimeError("Instagram refused the follow")

    def _react_async(self, tid, m, emoji, still_on):
        def go():
            try:
                if not still_on():
                    return
                snd = self.senders
                cl, lk = snd[next(self._rr) % len(snd)]
                with lk:
                    if not still_on():
                        return
                    if self.surface == "web":
                        self.web.direct_send_reaction(int(tid), m.id, emoji)
                    else:
                        cl.direct_send_reaction(int(tid), m.id, emoji)
            except Exception as e:
                self.notify(f"react failed: {e}")
        threading.Thread(target=go, daemon=True).start()

    def _deny(self, tid, uid, m, word):
        """Tell a non-admin who tried a real command that they can't (not for random '!text')."""
        if word != "stop" and word not in IG_COMMANDS:
            return
        now = time.time()
        with _CLAIM_LOCK:
            if now - _DENIED_AT.get((tid, uid), 0) < DENIED_COOLDOWN:
                return
            _DENIED_AT[(tid, uid)] = now
        self.log(f"blocked !{word} from non-admin {uid} in chat {tid}", "🚫")
        threading.Thread(target=lambda: self._safe_send(tid, DENIED, m), daemon=True).start()

    def _safe_send(self, tid, text, reply_to):
        try:
            self.send(tid, text, reply_to=reply_to)
        except Exception as e:
            self.notify(f"could not send denial: {e}")

    def _is_ig_admin(self, sender):
        admins = self.state.data.get(f"ig_admins:{self.owner_pk}", []) \
            + self.state.data.get(f"ig_admins_tg:{self.tg_owner}", [])      # set with /add in Telegram: also covers accounts hosted later
        return norm(sender) in [norm(a) for a in admins]

    def _is_tg_admin(self, sender):
        """Admins added from Telegram with /add: the only ones (besides the account itself) who may pause/resume it."""
        return norm(sender) in [norm(a) for a in self.state.data.get(f"ig_admins_tg:{self.tg_owner}", [])]

    def _message(self, th, m, users):
        tid, uid = th.id, str(m.user_id)
        text = (m.text or "").strip()
        sender = users.get(uid) or (self.username if uid == self.owner_pk else "")
        is_owner = uid == self.owner_pk or bool(m.is_sent_by_viewer)
        if text.startswith("!"):
            if is_owner or self._is_ig_admin(sender):
                self.log(f"{text[:200]}\nby @{sender or uid} in chat {tid}", "▶️")
                try:
                    self._command(th, m, text, users, is_owner)
                except Exception as e:
                    self.log(f"command failed: {text[:100]}\n{type(e).__name__}: {e}", "❌")
                    self.send(tid, f"error: {str(e)[:80]}", reply_to=m, autodelete=config.AUTODELETE_SECS)
                name = text[1:].split()[0].lower() if text[1:].split() else ""
                if is_owner and name not in ("menu", "ping", "status", "create"):
                    self.delete_later(tid, m.id, config.AUTODELETE_SECS)   # our own command goes too
            else:
                self._deny(tid, uid, m, text[1:].split(" ")[0].lower())
            return
        if text.startswith("-") and text[1:].split(" ")[0].lower() in STOP_KINDS:
            if is_owner or self._is_ig_admin(sender):
                self.log(f"{text[:100]}\nby @{sender or uid} in chat {tid}", "⏹")
                try:
                    self._stop_command(th, text, users, m)
                except Exception as e:
                    self.log(f"command failed: {text[:100]}\n{type(e).__name__}: {e}", "❌")
                    self.send(tid, f"error: {str(e)[:80]}", reply_to=m, autodelete=config.AUTODELETE_SECS)
                if is_owner and text[1:].split()[:1] != ["create"]:
                    self.delete_later(tid, m.id, config.AUTODELETE_SECS)
            else:
                self._deny(tid, uid, m, "stop")
            return
        # a creation is waiting for the email code: this message may be it
        ckey = f"ig:{self.owner_pk}:{tid}:{uid}"
        reply_id = str(getattr(m.reply, "id", "") or "") if getattr(m, "reply", None) else ""
        asked = self.create_prompts.get(ckey, ())
        if ckey in self.create_drafts and reply_id in asked and text and text[:1] not in ("!", "-") \
                and (is_owner or self._is_ig_admin(sender)):
            self._create_step(th, m, text, ckey)           # an answer to one of our questions
            return
        cjob = signup.pending(ckey)
        if cjob and cjob.state == "code" and reply_id in asked and (is_owner or self._is_ig_admin(sender)):
            if signup.looks_like_code(text) and signup.deliver_code(ckey, text):     # only a 6-digit reply to our message counts
                self.send(tid, "code received, finishing the account ...", reply_to=self._find_message(th, m.id) or m)
                return
        if self._is_event(m):       # reactions, joins/leaves, name changes etc. are not messages: never auto-respond
            return
        if is_owner and tid in self.sreact:
            self._react_async(tid, m, self.sreact[tid], lambda: tid in self.sreact)
        elif (tid, uid) in self.react and not is_owner:
            self._react_async(tid, m, self.react[(tid, uid)], lambda: (tid, uid) in self.react)
        handle = (sender or "").lstrip("@")
        mention = f"@{handle} " if handle else ""          # mention the person we are replying to
        if tid in self.swipe2 and not is_owner and uid not in HOSTED_PKS:   # never answer our own other accounts: no reply loops
            def go2(text=self.swipe2[tid], m=m):
                try:
                    time.sleep(self.account_offset())
                    self.send(tid, text, reply_to=m, cancelled=lambda: tid not in self.swipe2,
                              tally=self.tallies.setdefault(("swipe2", tid), Tally()))
                except Exception as e:
                    self.notify(f"swipe2 failed: {e}")
            threading.Thread(target=go2, daemon=True).start()
        if (tid, uid) in self.swipe1 and not is_owner and uid not in HOSTED_PKS:    # one reply per new message
            def go1(text=mention + self.swipe1[(tid, uid)], m=m):
                try:
                    time.sleep(self.account_offset())
                    self.send(tid, text, reply_to=m, cancelled=lambda: (tid, uid) not in self.swipe1,
                              tally=self.tallies.setdefault(("swipe1", tid, uid), Tally()))
                except Exception as e:
                    self.notify(f"swipe1 failed: {e}")
            threading.Thread(target=go1, daemon=True).start()

    def _find_message(self, th, msg_id):
        """Full message object (with the client_context Instagram needs to thread a reply)."""
        for x in th.messages:
            if x.id == msg_id:
                return x
        try:
            for x in self._cl().direct_messages(int(th.id), amount=40):
                if x.id == msg_id:
                    return x
        except Exception:
            pass
        return self._ref(msg_id)

    @staticmethod
    def _ref(msg_id):
        return DirectMessage(id=str(msg_id), timestamp=datetime.now(timezone.utc))

    def _uid_of(self, users, name):
        n = norm(name)
        for pk, un in users.items():
            if norm(un) == n:
                return pk
        return None

    # ------------------------------------------------------------ commands
    def _command(self, th, m, text, users, is_owner):
        tid = th.id
        parts = text.split()
        cmd = parts[0][1:].lower()
        args = parts[1:]
        rest = text[len(parts[0]):].strip()

        cmd_msg = self._find_message(th, m.id)      # answer as a reply to the command message

        keep = cmd in ("menu", "ping", "status", "create", "cancel")       # these answers stay; every other answer self-deletes

        def say(t):
            self.send(tid, t, reply_to=cmd_msg, autodelete=0 if keep else config.AUTODELETE_SECS)

        if cmd == "menu":
            if claim_menu(tid, m.id):
                say(IG_MENU)
        elif cmd == "ping":
            say(self.ping_text())
        elif cmd == "status":
            say("『 📊 𝗦𝗧𝗔𝗧𝗨𝗦 』\n━━━━━━━━━━━━\n" + self.status_text(tid))
        elif cmd == "stopall":
            n = self.stopchat(tid)          # only this chat; Telegram /stopall stops everything
            say(f"stopped everything in this chat ({n})")
        elif cmd in ("stopbot", "startbot"):
            sender = users.get(str(m.user_id)) or ""
            if not (is_owner or self._is_tg_admin(sender)):
                return say("only the account itself or an admin added with /add in Telegram can do this")
            if args and args[0].lstrip("@").lower() != (self.username or "").lower():
                return                                   # addressed to another hosted account: it answers
            if cmd == "stopbot":
                n = self.pause()
                say(f"⏸ @{self.username}: paused {n} task(s). !startbot resumes them" if n else f"@{self.username}: nothing running")
            else:
                n = self.resume()
                say(f"▶️ @{self.username}: resumed {n} task(s)" if n else
                    f"@{self.username}: nothing paused" + (" (in deep sleep)" if self.deep_cooled else ""))
        elif cmd == "setworkers":
            say(apply_workers(self.state, args[0] if args else ""))
        elif cmd == "setdelay":
            say(self.set_chat_delay(tid, args[0] if args else ""))
        elif cmd in ("add", "dis"):
            if not args:
                return say(f"usage: !{cmd} @username")
            say(self.set_admin(f"ig_admins:{self.owner_pk}", args[0], cmd == "add"))
        elif cmd == "create":
            key = f"ig:{self.owner_pk}:{tid}:{str(m.user_id)}"
            if signup.pending(key):
                return say("a creation is already running here. Send -create to stop it")
            if not HOST_CREATED:
                return say("creation is not available right now")
            if not rest:                      # guided: one question at a time, answer by replying to each
                self.create_drafts[key] = {"step": 0, "fields": {}}
                self.create_prompts[key] = set()
                return self._ask(tid, key, self.CREATE_Q[0][1], cmd_msg)
            try:
                fields = signup.parse_line(rest)
            except ValueError as e:
                return say(str(e))
            self._begin_create(tid, key, fields, cmd_msg)
        elif cmd == "cancel":
            ck = f"ig:{self.owner_pk}:{tid}:{str(m.user_id)}"
            job = signup.pending(ck)
            if job:
                signup.cancel(job)
            job = self.create_drafts.pop(ck, None) or job
            say("cancelled" if job else "nothing to cancel")
        elif cmd == "kick":
            if not args:
                return say("usage: !kick @username")
            uid = self._uid_of(users, args[0])
            if not uid:
                return say("user not found in this chat")
            if uid == self.owner_pk or uid in HOSTED_PKS:
                return say("can't kick a hosted account")
            res = self._pr(f"direct_v2/threads/{tid}/remove_users/",
                           data={"_uuid": self.cl.uuid, "user_ids": json.dumps([uid])}, with_signature=False)
            say(f"kicked {args[0]}" if res.get("status") == "ok" else f"could not kick {args[0]}")
        elif cmd == "approve":
            res = self._pr(f"direct_v2/threads/{tid}/participant_requests/", params={"page_size": 100})
            pending = [str(u.get("pk") or u.get("id")) for u in (res.get("users") or [])]
            pending = [p for p in pending if p and p != "None"]
            if not pending:
                return say("no pending requests in this chat")
            res = self._pr(f"direct_v2/threads/{tid}/approve_participant_requests/",
                           data={"_uuid": self.cl.uuid, "user_ids": json.dumps(pending)}, with_signature=False)
            say(f"approved {len(pending)} pending member(s)" if res.get("status") == "ok"
                else "could not approve (is this account an admin of the group?)")
        elif cmd == "kickbanned":
            targets = [(pk, un) for pk, un in users.items() if pk != self.owner_pk and pk not in HOSTED_PKS]
            self.send(tid, f"checking {len(targets)} member(s) for banned/deactivated accounts...", reply_to=cmd_msg)   # kept

            def run_kb():
                gone, err = [], None
                for i, (pk, un) in enumerate(targets):
                    if i:
                        time.sleep(random.uniform(1, 2))
                    try:
                        res = self._pr(f"users/{pk}/info/")
                        if not (res.get("user") or {}).get("username"):
                            gone.append((pk, un))
                    except LIMIT_ERRORS as ex:
                        err = f"stopped early, Instagram limited the lookups ({type(ex).__name__})"
                        break
                    except Exception as ex:
                        if "NotFound" in type(ex).__name__ or "not found" in str(ex).lower() or "404" in str(ex):
                            gone.append((pk, un))
                if gone:
                    kicked, failed = [], []
                    for pk, un in gone:          # one at a time: a single bad id fails a whole batch
                        try:
                            r2 = self._pr(f"direct_v2/threads/{tid}/remove_users/",
                                          data={"_uuid": self.cl.uuid, "user_ids": json.dumps([pk])},
                                          with_signature=False)
                            (kicked if r2.get("status") == "ok" else failed).append(un or pk)
                        except Exception as ex:
                            failed.append(un or pk)
                            self.log(f"kickbanned could not remove {un or pk}: {type(ex).__name__}: {str(ex)[:200]}", "❌")
                        time.sleep(random.uniform(1, 2))
                    msg = f"found {len(gone)} banned/deactivated: kicked {len(kicked)}" + (f", failed {len(failed)}: " + ", ".join(failed) if failed else "")
                else:
                    msg = "no banned or deactivated accounts found"
                self.send(tid, msg + (f"\n{err}" if err else ""), reply_to=cmd_msg)   # kept: it lists the accounts that could not be kicked
            threading.Thread(target=run_kb, daemon=True).start()
        elif cmd == "addbots":
            # Every hosted account in this chat sees the command; exactly one of them (and only one run per chat
            # at a time) does the adding, so accounts never add each other at the same moment.
            if not claim_menu(tid, ("addbots", m.id)):
                return
            with _CLAIM_LOCK:
                if tid in _ADDING:
                    return say("already adding accounts to this chat, wait for it to finish")
                _ADDING.add(tid)
            have = set(users) | {self.owner_pk}
            todo = [e for e in list(ALL_ENGINES)
                    if e.tg_owner == self.tg_owner and e.cl and e.owner_pk not in have]
            if not todo:
                with _CLAIM_LOCK:
                    _ADDING.discard(tid)
                return say("all your hosted accounts are already in this chat")
            say(f"adding {len(todo)} hosted account(s)...")

            def run_ab():
                ok, bad = [], []
                for i, e in enumerate(todo):
                    if i:
                        time.sleep(random.uniform(2, 4))
                    try:
                        res = self._pr(f"direct_v2/threads/{tid}/add_user/",
                                       data={"_uuid": self.cl.uuid, "user_ids": json.dumps([str(e.owner_pk)])},
                                       with_signature=False)
                        (ok if res.get("status") == "ok" else bad).append("@" + e.username)
                    except Exception as ex:
                        bad.append("@" + e.username)
                        self.log(f"addbots could not add @{e.username}: {type(ex).__name__}: {str(ex)[:200]}", "❌")
                with _CLAIM_LOCK:
                    _ADDING.discard(tid)
                self.send(tid, "added: " + (", ".join(ok) or "none") + ("\nfailed: " + ", ".join(bad) if bad else ""),
                          reply_to=cmd_msg, autodelete=config.AUTODELETE_SECS)
            threading.Thread(target=run_ab, daemon=True).start()
        elif cmd == "follow":
            uname = (args[0] if args else "").lstrip("@")
            only = (args[1] if len(args) > 1 else "").lstrip("@")
            if not uname:
                return say("usage: !follow <username>  (all accounts)  or  !follow <username> <bot username>  (one account)")
            if not claim_menu(tid, ("follow", m.id)):      # one account runs it for the whole group
                return
            live = [e for e in list(ALL_ENGINES) if e.cl and not e.deep_cooled]      # global: every hosted account, in this chat or not
            if only:
                group = [e for e in live if norm(e.username) == norm(only)]
                if not group:
                    return say(f"no active hosted account @{only}")
            else:
                group = live
            say(f"following @{uname} with {len(group)} account(s)...")

            def run_follow():
                ok, bad = [], []
                for i, e in enumerate(group):
                    if i:
                        time.sleep(random.uniform(3, 6))      # spread follows out
                    try:
                        e.follow_user(uname)
                        ok.append("@" + e.username)
                    except Exception as ex:
                        bad.append(f"@{e.username} ({type(ex).__name__}: {str(ex)[:80]})")
                self.send(tid, "followed: " + (", ".join(ok) or "none") + ("\nfailed: " + "; ".join(bad) if bad else ""),
                          reply_to=cmd_msg, autodelete=config.AUTODELETE_SECS)
            threading.Thread(target=run_follow, daemon=True).start()
        elif cmd == "addmem":
            uname = (args[0] if args else "").lstrip("@")
            if not uname:
                return say("usage: !addmem <username>")
            try:
                pk = self._cl().user_id_from_username(uname)
                res = self._pr(f"direct_v2/threads/{tid}/add_user/",
                               data={"_uuid": self.cl.uuid, "user_ids": json.dumps([str(pk)])},
                               with_signature=False)
                ok = res.get("status") == "ok"
            except Exception as ex:
                ok = False
                self.log(f"addmem @{uname} failed: {type(ex).__name__}: {str(ex)[:300]}", "❌")
            say(f"added @{uname}" if ok else f"couldn't add @{uname} (their privacy settings may not allow it)")
        elif cmd == "swipe":
            if not rest:
                return say("usage: !swipe <text> (as a reply to a message)")
            if not m.reply:
                return say("reply to a message with !swipe <text>")
            target = self._find_message(th, m.reply.id)

            tally = Tally()

            def loop(ev):
                while not ev.is_set():
                    self.send(tid, rest, reply_to=target, cancelled=ev.is_set, tally=tally)
                    ev.wait(self.delay(tid))
            self._start(("swipe", tid), loop, tid=tid)
        elif cmd == "swipe1":
            if len(args) < 2:
                return say("usage: !swipe1 @username <text>")
            uid = self._uid_of(users, args[0])
            if not uid:
                return say("user not found in this chat")
            # one reply per NEW message from that person (not a loop), mentioning them
            self.swipe1[(tid, uid)] = text.split(None, 2)[2]
            self.tallies[("swipe1", tid, uid)] = Tally()
            say(f"replying once to every new message from {args[0]}. Stop with -swipe1 {args[0]} or !stopall")
        elif cmd == "swipe2":
            if not rest:
                return say("usage: !swipe2 <text>")
            self.swipe2[tid] = rest
            self.tallies[("swipe2", tid)] = Tally()
            say("replying to every new message in this chat. Stop with -swipe2 or !stopall")
        elif cmd == "sreact":
            if not args:
                return say("usage: !sreact <emoji>")
            self.sreact[tid] = args[0]
            say(f"reacting {args[0]} to every new message sent from this account in this chat. Stop with -sreact")
        elif cmd == "react":
            if not args:
                return say("usage: !react <emoji> (as a reply to the person's message)")
            if not m.reply:
                return say("reply to that person's message with !react <emoji>")
            target = self._find_message(th, m.reply.id)
            uid = str(getattr(target, "user_id", "") or getattr(m.reply, "user_id", "") or "")
            if not uid or uid == "None":
                return say("could not tell who that message is from")
            self.react[(tid, uid)] = args[0]
            say(f"reacting {args[0]} to every new message from {users.get(uid, 'them')}. Stop with -react")
        elif cmd == "nclock":
            if not rest:
                return say("usage: !nclock <text>")
            if not th.is_group:
                return say("name lock works in group chats")
            if ("nc", tid) in self.tasks:            # a rename loop would fight the lock
                self.tasks.pop(("nc", tid)).set()
            self.nclocks[tid] = rest
            if th.thread_title != rest:
                self._title(tid, rest)
        elif cmd == "nopfp":
            if not th.is_group:
                return say("nopfp works in group chats")
            self.pfplocks[tid] = {"ts": 0}
            ok, why = self._remove_photo(tid, force=True)        # also a live test of the removal call
            say("nopfp on: the group photo is removed every time someone changes it. Stop with -nopfp"
                + ("\nremoved the current photo." if ok else f"\ncould not remove the photo right now: {why[:200]}"))
        elif cmd == "nc":
            if not rest:
                return say("usage: !nc <text>")
            if not th.is_group:
                return say("name changer works in group chats")
            self.nclocks.pop(tid, None)               # the lock would fight the loop
            name_hearts = itertools.cycle(NC_HEARTS)

            def loop(ev):
                # Never stops on its own: a failed rename (Instagram's generic "something went wrong", a limit,
                # a block) only costs a short pause, then the next rename is tried. Stop it with -nc / !stopall.
                fails, last_log = 0, 0.0
                while not ev.is_set():
                    snd = self.senders
                    cl, lk = snd[next(self._rr) % len(snd)]
                    wait = self.delay(tid)
                    with lk:
                        if ev.is_set():
                            return
                        try:
                            self._title(tid, f"{rest} {next(name_hearts)}")
                            fails = 0
                        except Exception as e:
                            fails += 1
                            if time.time() - last_log > 15:          # log at most every 15 s, not every failure
                                last_log = time.time()
                                self.log(f"rename failed ({fails} in a row), retrying: {type(e).__name__}: {str(e)[:120]}", "⚠️")
                            wait = max(wait, min(0.25 * fails, 3))   # short growing pause, 3 s at most
                    ev.wait(wait)
            self._start(("nc", tid), loop, tid=tid)      # all sender connections rename in parallel (was one)
            say("changing the group name in a loop. Stop with -nc or !stopall")
        elif cmd == "attack":
            if not args:
                return say("usage: !attack @username")
            uid = self._uid_of(users, args[0])
            if not uid:
                return say("user not found in this chat")
            if not self.state["attacks"]:
                return say("no attack texts saved. Use /add attack <text> in Telegram")

            counter = itertools.count()
            tally = Tally()
            handle = (users.get(uid) or args[0]).lstrip("@")

            def loop(ev):
                while not ev.is_set():
                    texts = self.state["attacks"]
                    if not texts:
                        return
                    tgt = self.latest.get((tid, uid))
                    if tgt:
                        self.send(tid, f"@{handle} {texts[next(counter) % len(texts)]}", reply_to=tgt, cancelled=ev.is_set, tally=tally)
                    ev.wait(self.delay(tid))
            self._start(("attack", tid, uid), loop, tid=tid)
        else:
            say("unknown command. Try !menu")

    CREATE_Q = [("name", "Send the first and last name for the account."),
                ("username", "Send the username you want (letters, digits, dots, underscores; 3-30 characters)."),
                ("email", "Send the email address for the account. It must not be used on Instagram yet.")]

    def _ask(self, tid, key, text, reply_to):
        """Send a question and remember its id: only replies to it are taken as the answer."""
        sent = self.send(tid, text + "\n\n(reply to this message)", reply_to=reply_to)
        if sent is not None and getattr(sent, "id", None):
            self.create_prompts.setdefault(key, set()).add(str(sent.id))

    def _create_step(self, th, m, text, key):
        tid = th.id
        d = self.create_drafts[key]
        field, prompt = self.CREATE_Q[d["step"]]
        err = {"name": signup.name_error, "username": signup.username_error, "email": signup.email_error}[field](text.strip())
        reply = self._find_message(th, m.id) or m
        if err:
            return self._ask(tid, key, f"{err}. Try again. {prompt}", reply)
        d["fields"][field] = text.strip()
        d["step"] += 1
        if d["step"] < len(self.CREATE_Q):
            return self._ask(tid, key, self.CREATE_Q[d["step"]][1], reply)
        self.create_drafts.pop(key, None)
        self._begin_create(tid, key, d["fields"], reply)

    def _begin_create(self, tid, key, fields, reply_to):
        try:
            job = signup.start(key, fields, self._notify, self.tg_owner)
        except ValueError as e:
            return self.send(tid, str(e), reply_to=reply_to)
        job.on_done = lambda u, s, j: self._created(u, s, j, tid)
        self.create_prompts[key] = set()
        self._ask(tid, key, f"creating @{job.username} ... Instagram will email a 6-digit code to {job.email}. "
                            f"Reply to this message with the code.", reply_to)

    def _created(self, username, sid, job, tid):
        """A !create finished: host it and report in the chat it was started from."""
        try:
            HOST_CREATED(job.tg_owner, username, sid, job.password)
            self.send(tid, f"created and hosted @{username}. password: {job.password}\nsession + password were sent to the session bot")
        except Exception as e:
            self.log(f"created @{username} but hosting failed: {type(e).__name__}: {str(e)[:200]}", "❌")
            self.send(tid, f"created @{username} but hosting failed: {str(e)[:120]}\nthe session was saved, try /host @{username}")

    def _stop_command(self, th, text, users, m=None):
        """-swipe / -swipe1 [@user] / -attack [@user] / -nclock: stop one kind of command in this chat."""
        tid = th.id
        reply = self._find_message(th, m.id) if m is not None else None     # answer as a reply to the command
        parts = text.split()
        kind = parts[0][1:].lower()
        if kind == "create":
            key = f"ig:{self.owner_pk}:{tid}:{str(m.user_id) if m is not None else ''}"
            job = signup.pending(key)
            if job:
                signup.cancel(job)
            job = self.create_drafts.pop(key, None) or job
            return self.send(tid, "creation cancelled" if job else "no creation running here", reply_to=reply,
                             autodelete=0)
        uid = None
        if kind == "react" and len(parts) == 1 and m is not None and m.reply:
            t = self._find_message(th, m.reply.id)
            uid = str(getattr(t, "user_id", "") or "") or None
        elif len(parts) > 1 and kind in ("swipe1", "attack", "react"):
            uid = self._uid_of(users, parts[1])
            if not uid:
                return self.send(tid, "user not found in this chat", reply_to=reply, autodelete=config.AUTODELETE_SECS)
        n = self.stopchat(tid, kind, uid)
        self.send(tid, f"stopped {kind}" + (" for that person" if uid else "") if n else f"no {kind} running in this chat", reply_to=reply, autodelete=config.AUTODELETE_SECS)

    def set_delay(self, val):
        return self.state.set_delay(val)

    def set_admin(self, key, user, add):
        return self.state.set_admin(key, user, add)