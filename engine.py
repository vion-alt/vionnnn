from types import SimpleNamespace
import collections, copy, itertools, json, random, os, pickle, re, shutil, threading, time, traceback
from datetime import datetime, timezone

from igcompat import Client
from instagrapi.exceptions import (ClientConnectionError, TwoFactorRequired, LoginRequired, ClientForbiddenError, ClientThrottledError,
                                   RateLimitError, PleaseWaitFewMinutes, FeedbackRequired, ClientNotFoundError)
from instagrapi.types import DirectMessage

import config
import logs
import proxies
import signup
import beef
import ai
import realtime
import song
import tts
from menu import IG_MENU, SEP
from webapi import WebClient, IosClient, BLOCK, extract_direct_thread, ACTION_DESC


class BoundedSet:
    """A set that forgets its oldest entries, so a busy group (100 msg/s) cannot eat the memory."""
    def __init__(self, cap=60000):
        self.cap, self._d = cap, collections.OrderedDict()

    def add(self, k):
        self._d[k] = 1
        while len(self._d) > self.cap:
            self._d.popitem(last=False)

    def __contains__(self, k):
        return k in self._d

    def clear(self):
        self._d.clear()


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


IG_COMMANDS = ("menu", "ping", "status", "stopall", "setdelay", "add", "dis", "admin", "swipe", "swipe1", "swipe2", "autobeef", "autobeef1", "autobeef2", "autobeef3", "chod", "chod1",
               "sreact", "react", "nclock", "nopfp", "nc", "attack", "kick", "addbots", "follow", "addmem", "kickbanned", "setworkers", "approve", "stopbot", "startbot", "create", "cancel", "theme", "pfp", "unfollow", "warmup", "medspam", "tts", "song", "ai", "gc", "chats")
DENIED = "⚠️ Access denied. You can't use this bot or its commands, you're not superior enough to vion."
LIMIT_ERRORS = (ClientThrottledError, RateLimitError, PleaseWaitFewMinutes, FeedbackRequired, ClientForbiddenError)
DENIED_COOLDOWN = float(os.getenv("DENIED_COOLDOWN", "30"))   # tell the same person "access denied" once per 30 s (per hosted account)
_CLAIM_LOCK = threading.Lock()
_DENIED_AT = {}               # (account, thread_id, user_pk) -> last denial time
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
    """Set the number of parallel senders for every hosted account (1-30, default 10)."""
    try:
        n = int(val)
    except (TypeError, ValueError):
        return f"workers: {state.data.get('workers', config.SEND_WORKERS)}. usage: setworkers <1-30>"
    if not 1 <= n <= 30:
        return "workers must be between 1 and 30"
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

def _warm_imports():
    for name in ("gtts", "yt_dlp", "imageio_ffmpeg", "requests"):
        try:
            __import__(name)
        except Exception:
            pass
    try:
        tts._ffmpeg()
    except Exception:
        pass


threading.Thread(target=_warm_imports, daemon=True).start()     # first !tts / !song would otherwise import these
MEDIA_JOBS = threading.Semaphore(2)     # at most 2 downloads/conversions (!song, !tts) at once, so they never starve tasks
STOP_KINDS = ("swipe", "swipe1", "swipe2", "autobeef", "autobeef1", "autobeef2", "autobeef3", "chod", "chod1", "attack", "nclock", "nopfp", "nc", "theme", "sreact", "react", "create", "unfollow", "warmup", "medspam")
NC_HEARTS = ("🤍", "🩷", "🩶", "🖤")
# Instagram has no public theme call in the Instagram library; these are the app's private endpoints (tried in order,
# the first one that works is remembered) and the theme ids !theme cycles through.
THEME_ENDPOINTS = ("direct_v2/threads/{tid}/set_thread_theme/", "direct_v2/threads/{tid}/update_thread_theme/",
                   "direct_v2/threads/{tid}/set_theme/", "direct_v2/threads/{tid}/update_theme/",
                   "direct_v2/threads/{tid}/change_theme/", "direct_v2/threads/set_thread_theme/",
                   "direct_v2/threads/update_thread_theme/")
_IG_PHOTO_DOWN_UNTIL = [0.0]          # !pfp skips the Instagram upload until this time after a failed upload
_LOCK_GUARD = threading.Lock()
_LOCK_SHARED = {}                    # thread id -> {"mutex", "at"}: all hosted accounts share it, so one rename per change
THEME_MIN_DELAY, THEME_MAX_DELAY = 1.0, 2.0      # !theme waits between 1 and 2 s per change (theme only)
# Current theme ids, captured live from Instagram's realtime pushes (Football, Sky Garden, Love, Foliage, Loops,
# Googly Eyes, Lo-Fi, Pickleball). The older ids that were here are no longer used by the app.
THEME_IDS = ("194982117007866", "1270018811678277", "741311439775765", "1633544640877832", "976389323536938",
             "1135895321099254", "1060619084701625", "375805881509551")


class ThemeUnsupported(Exception):
    pass


class PacedEvent(threading.Event):
    """Stop flag whose wait() keeps each worker on a fixed time grid.
    A worker's next wake-up is the previous wake-up plus the delay, not "now plus the delay", so the time a
    request takes never shifts that worker. Workers start 1/n of a delay apart (see Engine._start), so
    they stay evenly spread for as long as the task runs."""
    def __init__(self):
        super().__init__()
        self._tl = threading.local()

    def anchor(self):
        """Call once when a worker starts: its grid begins at this moment, not after its first request."""
        self._tl.next = time.monotonic()

    def wait(self, timeout=None):
        if timeout is None or timeout <= 0 or self.is_set():
            return super().wait(timeout)
        now = time.monotonic()
        nxt = getattr(self._tl, "next", None)
        if nxt is None or nxt < now - timeout:        # first call, or fell far behind: re-sync to now
            nxt = now
        nxt += timeout
        self._tl.next = nxt
        return super().wait(max(0.0, nxt - now))


def is_1404006(e):
    """True for Instagram's transient 'ClientForbiddenError 1404006' (status 403) on thread edits."""
    if not isinstance(e, ClientForbiddenError):
        return False
    jd = getattr(e, "json_data", None) or {}
    resp = getattr(e, "response", None)
    code = str(jd.get("status_code") or getattr(resp, "status_code", "") or "")
    return code == "403" or "1404006" in str(e) or str(jd.get("error_code", "")) == "1404006"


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
        self.api = threading.RLock()  # Instagram client is not thread-safe
        self.tasks = {}               # key -> Event
        self.warm_ev = None           # Event of the human-like reels activity (one per account)
        self.warm_stats = {"watched": 0, "liked": 0, "cycles": 0}
        self.unfollow_ev = None       # Event of the running !unfollow job (one per account)
        self.unfollow_stats = None    # {'done','failed','started'} of the running / last !unfollow job
        self.task_defs = {}           # key -> (fn, workers, tid): lets a paused task be started again
        self.specs = {}               # key -> the command that started it: saved to disk, run again after a restart
        self._persist = False         # True once the saved tasks were loaded; only then may the file be written
        self._persist_lock = threading.Lock()
        self._persisted = None
        self.paused = None            # snapshot taken by /stop, restored by /start
        self.nclocks = {}             # thread_id -> title
        self._fast_n = {}             # command message id -> how many things the instant-stop already stopped
        self._lock_keepers = {}       # thread_id -> Event: the one thread that restores a locked name
        self._lock_seen = {}          # thread_id -> last group name seen
        self.create_drafts = {}       # "ig:owner:chat:user" -> {"step", "fields"} for the guided !create
        self.create_prompts = {}      # same key -> ids of OUR question messages (only replies to these count)
        self.pfplocks = {}            # thread_id -> {"path": saved photo file, "ts": last restore time}
        self.tallies = {}             # (kind, thread_id[, user_pk]) -> Tally for swipe1/swipe2 replies
        self.swipe1 = {}              # (thread_id, user_pk) -> text
        self.denied_at = {}           # (thread_id, user_pk) -> last time we told them no
        self.beef1 = {}               # (thread_id, user_pk) -> True (autobeef1: one line per new message from that person)
        self.beef3 = {}               # (thread_id, user_pk) -> True (autobeef3: like autobeef1 but long lines)
        self.beef2 = {}               # thread_id -> True (autobeef2: answer every new message with a fresh line)
        self.chod = {}                # (thread_id, user_pk) -> counter (saved Telegram texts, per message of that person)
        self.chod1 = {}               # thread_id -> counter (saved Telegram texts, for every new message)
        self.swipe2 = {}              # thread_id -> text (reply to every new message from anyone)
        self.sreact = {}              # thread_id -> emoji (react to every new message sent by this account)
        self.react = {}               # (thread_id, user_pk) -> emoji (react to every new message from that person)
        self.latest = {}              # (thread_id, user_pk) -> newest DirectMessage
        self._cc_cache = collections.OrderedDict()   # message id -> message with its client_context (for quoting)
        self.seen = BoundedSet()
        self._mqtt_until = 0.0                # until then sends go over the realtime connection first
        self._mqtt_fails = 0
        self._msgcache = collections.OrderedDict()   # message id -> DirectMessage (reply targets are found here, no request)
        self._titles = {}                     # thread id -> title (for !chats / !gc)
        self._chat_list = []                  # thread ids from the last !chats, in order
        self._rtq = {}                        # thread id -> pending pushes (one worker per chat, see _rt_enqueue)
        self._rtq_lock = threading.Lock()
        self._tl = threading.local()          # .remote = True while !gc runs a command in another chat
        self.start_ts = time.time()
        self.poller = None
        self.last_rtt = 0
        self.started = time.time()
        self.poll_gen = 0
        self._gap_lock = threading.Lock()
        self._next_poll = 0.0
        self.last_activity = 0.0              # last time a new message arrived (keeps polling fast for a while)
        self.rt = None                        # realtime (push) listener, see realtime.py
        self._poke = threading.Event()        # set by a realtime push: check the inbox now
        self._last_req = 0.0
        self._rt_miss = 0                     # messages the poll found that no push announced
        self._rt_bad_until = 0.0              # realtime not trusted until then (polls at the normal rate)
        self._seq = None
        self._rt_threads = {}                 # thread id -> raw thread data kept for push handling
        self._proc_lock = threading.RLock()   # one inbox snapshot is processed at a time (several lanes poll)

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
    RESTRICTION_TEXT = {
        "ClientForbiddenError": "Instagram is blocking this account's requests (1404006 / action block). DMs and renames may fail.",
        "ClientThrottledError": "Instagram is rate limiting this account (too many requests).",
        "RateLimitError": "Instagram is rate limiting this account.",
        "PleaseWaitFewMinutes": "Instagram says: please wait a few minutes (temporary restriction).",
        "FeedbackRequired": "Instagram flagged this account's activity (feedback required / action blocked).",
        "LoginRequired": "Instagram says the login is invalid or was logged out.",
        "ChallengeRequired": "Instagram wants a security check (challenge) on this account.",
    }

    def _restriction_alert(self, err, cooldown=600):
        """Tell the owner on Telegram that this account hit a restriction (once per kind per 10 minutes)."""
        try:
            kind = type(err).__name__
            now = time.time()
            seen = self.__dict__.setdefault("_alerted", {})
            if now - seen.get(kind, 0) < cooldown:
                return
            seen[kind] = now
            why = self.RESTRICTION_TEXT.get(kind, f"Instagram restricted this account ({kind}).")
            self._notify(f"🚨 @{self.username or '?'}: {why}\n{str(err)[:160]}")
        except Exception:
            pass

    def _note_send_limit(self, err):
        """A SEND hit a limit: tell the owner and log it, but do NOT widen the inbox polling interval,
        otherwise a stop command typed while spam is running is read up to 15 s late."""
        self._restriction_alert(err)
        self.limit_at = time.time()

    def _note_limit(self, err):
        """A limit happened: never stop, just pause briefly between inbox checks and log it."""
        self.limit_at = time.time()
        self._restriction_alert(err)
        if getattr(self, "proxy", None) and isinstance(err, ClientThrottledError):
            proxies.mark_failed(self.proxy)        # 429 through this proxy: new accounts skip it for 5 minutes
        self.backoff = config.LIMIT_PAUSE
        if time.time() - self.__dict__.get("_limit_logged", 0) > 60:     # once a minute: it repeats every check
            self._limit_logged = time.time()
            self.log(f"Instagram is refusing inbox checks ({type(err).__name__}); still working, "
                     f"next check in {self.backoff:.0f}s", "⚠️")

    def _gap(self):
        """Minimum time between two inbox requests of this account (all pollers together)."""
        hot = bool(self.tasks or self.swipe1 or self.swipe2 or self.nclocks) \
            or time.time() - self.last_activity < config.POLL_HOT_SECS
        if self._rt_healthy():          # pushes tell us when something happens: the poll is only a safety net
            return max(config.RT_GAP_HOT if hot else config.RT_GAP_IDLE, self.backoff)
        return max(config.POLL_GAP_HOT if hot else config.POLL_GAP_IDLE, self.backoff)

    def _rt_healthy(self):
        rt = self.rt
        return bool(rt and rt.connected and rt.subscribed)

    def _rt_only(self):
        """Pushes are live and polling is switched off: the inbox is not asked for anything."""
        return self._rt_healthy() and config.RT_GAP_IDLE <= 0

    def _rt_seq(self):
        """Start point for the push subscription. The pending inbox gives one without touching the (blockable)
        main inbox; after the first connect the last pushed seq_id is used so a reconnect replays what was missed."""
        if not self._seq:
            with self.rx_lock:
                r = self.rx_cl.private_request("direct_v2/pending_inbox/", params={"limit": 1})
            self._seq = (r.get("seq_id"), r.get("snapshot_at_ms") or int(time.time() * 1000))
        return self._seq

    _RT_ITEM = re.compile(r"^/direct_v2/threads/(\d+)/items/(\d+)$")
    _RT_TITLE = re.compile(r"^/direct_v2/threads/(\d+)/title$")
    _RT_PEOPLE = re.compile(r"^/direct_v2/threads/(\d+)/(?:participants|users|admin_user_ids)(?:/|$)")

    def _rt_thread_raw(self, tid, force=False):
        """The group's details (members, title ...), fetched once per chat and then kept up to date from pushes."""
        raw = self._rt_threads.get(tid)
        if raw is None or force:
            with self.rx_lock:
                raw = self.rx_cl.private_request(f"direct_v2/threads/{tid}/",
                                                 params={"visual_message_return_type": "unseen", "limit": 1})["thread"]
            raw["items"] = []
            self._rt_threads[tid] = raw
        return raw

    def _rt_event(self, events):
        """A push from Instagram (list of events). New messages go straight into the normal handler, so nothing
        has to ask the inbox for them."""
        if not isinstance(events, list):
            return
        self.last_activity = time.time()
        items, titles, stale = {}, {}, set()
        for ev in events:
            if not isinstance(ev, dict):
                continue
            if ev.get("seq_id") and self._seq:
                self._seq = (max(int(ev["seq_id"]), int(self._seq[0] or 0)), self._seq[1])
            for d in ev.get("data") or []:
                path, op = d.get("path", ""), d.get("op")
                m = self._RT_ITEM.match(path)
                if m and op == "add":
                    try:
                        items.setdefault(m.group(1), []).append(json.loads(d["value"]))
                    except Exception:
                        pass
                    continue
                m = self._RT_TITLE.match(path)
                if m and op in ("replace", "add"):
                    v = d.get("value")
                    try:
                        v = json.loads(v) if isinstance(v, str) and v[:1] in "\"{[" else v
                    except Exception:
                        pass
                    titles[m.group(1)] = v if isinstance(v, str) else (v or {}).get("title", "")
                    continue
                m = self._RT_PEOPLE.match(path)
                if m:
                    stale.add(m.group(1))
        for tid in set(items) | set(titles) | stale:
            self._rt_enqueue(tid, items.get(tid, []), titles.get(tid), tid in stale)

    def _rt_enqueue(self, tid, items, title, stale):
        """One worker per chat drains everything that arrived meanwhile in ONE pass. A burst of 100 messages a second
        used to start 100 threads that all fought over the same locks and requests (so commands got lost); now the
        burst is batched, nothing is dropped and the order is kept."""
        with self._rtq_lock:
            q = self._rtq.setdefault(tid, {"items": [], "title": None, "stale": False, "run": False})
            q["items"].extend(items)
            if title is not None:
                q["title"] = title
            q["stale"] = q["stale"] or stale
            if q["run"]:
                return
            q["run"] = True
        threading.Thread(target=self._rt_drain, args=(tid,), daemon=True).start()

    def _rt_drain(self, tid):
        while True:
            with self._rtq_lock:
                q = self._rtq[tid]
                if not q["items"] and q["title"] is None and not q["stale"]:
                    q["run"] = False
                    return
                items, title, stale = q["items"], q["title"], q["stale"]
                q["items"], q["title"], q["stale"] = [], None, False
            self._rt_process(tid, items, title, stale)

    def _senders_known(self, raw, items):
        known = {str(u.get("pk") or u.get("pk_id") or u.get("id")) for u in (raw.get("users") or []) if isinstance(u, dict)}
        known.add(str(self.owner_pk))
        return all(str(i.get("user_id")) in known for i in items)

    def _rt_refresh(self, tid):
        try:
            self._rt_thread_raw(tid, force=True)
        except Exception:
            pass

    def _rt_process(self, tid, items, title, stale):
        try:
            try:
                cached = self._rt_threads.get(tid)
                if stale and cached is not None and self._senders_known(cached, items):
                    # members changed, but everyone who just wrote is already known: handle the messages now with
                    # the details we have and refresh them in the background (a command must not wait for a request)
                    raw = cached
                    threading.Thread(target=self._rt_refresh, args=(tid,), daemon=True).start()
                else:
                    raw = self._rt_thread_raw(tid, force=stale)
            except Exception as ex:
                # the chat details could not be fetched (rate limit ...): never drop the messages, in particular a
                # command. Use the details we already have, or a bare chat, and refresh them on the next push.
                raw = self._rt_threads.get(tid) or {
                    "thread_id": tid, "thread_v2_id": tid, "users": [], "items": [], "is_group": True,
                    "thread_title": self._titles.get(tid, ""), "last_activity_at": int(time.time() * 1000000),
                    "admin_user_ids": [], "muted": False, "named": False, "canonical": False, "pending": False,
                    "archived": False, "thread_type": "group", "folder": 0, "vc_muted": False, "mentions_muted": False,
                    "approval_required_for_new_members": False, "input_mode": 0}
                self.log(f"chat details unavailable, handling push without them ({type(ex).__name__})", "⚠️")
            if title is not None:
                raw["thread_title"] = title
            uniq = {str(i.get("item_id")): i for i in items}
            th = extract_direct_thread(copy.deepcopy(dict(raw, items=sorted(uniq.values(), key=lambda i: i.get("timestamp", 0), reverse=True))))
            with self._proc_lock:
                self._thread(th)
        except Exception as ex:
            self.log(f"realtime push could not be handled ({type(ex).__name__}: {str(ex)[:120]})", "⚠️")

    def _rt_start(self, cl):
        self._rt_stop()
        if not config.REALTIME:
            return
        try:
            self.rt = realtime.Realtime(cl, self._rt_event, self._rt_seq, self.log, self.proxy, self._rt_reset)
            self.rt.start()
        except Exception as e:
            self.rt = None
            self.log(f"realtime not started: {type(e).__name__}: {e}")

    def _rt_reset(self):
        self._seq = None

    def _rt_stop(self):
        if self.rt:
            self.rt.stop()
            self.rt = None

    def _poll_wait(self):
        """Request governor shared by the main poller and the extra lanes: however many pollers run, the account
        makes at most one inbox request per _gap(). Fast (hot) while something is running or chats are active,
        slow (idle) otherwise. Instagram blocks DMs on accounts that poll at machine speed."""
        while True:
            with self._gap_lock:
                now = time.time()
                poked = self._poke.is_set() and self._rt_healthy()
                ready = max(now, self._last_req + config.RT_MIN_GAP) if poked else max(now, self._next_poll)
                if ready <= now:
                    self._poke.clear()
                    self._last_req = now
                    self._next_poll = now + self._gap()
                    return
            if poked:
                time.sleep(ready - now)
            else:
                self._poke.wait(min(ready - now, 1.0) if self._rt_healthy() else ready - now)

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
        cl.prime()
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
            self._restriction_alert(ClientForbiddenError("DM inbox blocked at login (1404006)"))
            self._switch_surface("web", ClientForbiddenError("1404006 at login"))
            if self.surface == "web":          # the web fallback is off by default: nothing to check then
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
            self._restriction_alert(ClientForbiddenError("DM inbox blocked at startup (1404006)"))
            self._switch_surface("web", ClientForbiddenError("1404006 at restore"))
        self.load_tasks()

    @staticmethod
    def _clone(cl):
        c2 = Client(settings=cl.get_settings(), proxy=cl.proxy)
        c2.request_timeout = 0
        c2.authorization_data = dict(cl.authorization_data)
        c2.prime()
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
        self._wk = threading.local()          # which task worker the current thread is (own sender each)
        # Utility commands (!ping, !menu, !tts, !song, !pfp ...) use their own two connections, so they never wait
        # on, or hold up, the senders that running tasks (!swipe, !attack, !nc ...) and swipe replies are using.
        self.cmd_senders = [(self._clone(cl), threading.Lock()) for _ in range(4)]
        self._cmd_grow = threading.Lock()
        # Receiving has its own connection too: chat-detail lookups for incoming pushes never share a client or
        # lock (self.api) with the poller, the senders or the commands, so a busy account still hears commands at once.
        self.rx_cl = self._clone(cl)
        self.rx_lock = threading.Lock()
        self.ping_cl = self._clone(cl)       # dedicated connection so ping never queues behind polling/sending
        self.ping_lock = threading.Lock()
        self.owner_pk = str(cl.user_id)
        self.web = None
        self.surface = "app"
        self._web_since = 0.0
        self.backoff = 0.0
        self._rt_miss, self._rt_bad_until = 0, 0.0
        HOSTED_PKS.add(self.owner_pk)
        if self not in ALL_ENGINES:
            ALL_ENGINES.append(self)
        self.seen.clear()
        self.start_ts = time.time()
        self.started = time.time()
        self.poll_gen += 1
        self.poller = threading.Thread(target=self._poll, args=(self.poll_gen,), daemon=True)
        self.poller.start()
        threading.Thread(target=self._keepalive, args=(self.poll_gen,), daemon=True).start()
        self._rt_start(cl)
        if config.WARMUP:
            self.start_warmup(first_delay=random.uniform(60, 180))
        # Extra inbox checkers, each on its own connection and staggered, so a new message is seen after about
        # (one request time / lanes) instead of a whole request time. See _poll_lane.
        lanes = max(1, config.POLL_LANES)
        for i in range(1, lanes):
            threading.Thread(target=self._poll_lane,
                             args=(self.poll_gen, self._clone(cl), i * config.POLL_GAP_HOT / lanes),
                             daemon=True).start()

    def logout(self):
        self.stopall()
        self._rt_stop()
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

    def fast_threads(self, limit=4, msgs=5, cl=None):
        """Small inbox request (the library's default asks for 20 threads and takes ~4s)."""
        cl = cl or self.cl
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
        if res.get("seq_id") is not None:
            self._seq = (res.get("seq_id"), res.get("snapshot_at_ms") or int(time.time() * 1000))
        return [extract_direct_thread(t) for t in res.get("inbox", {}).get("threads", [])]

    def ping(self):
        """Real ping: one fresh request to Instagram on the dedicated, already-open ping connection; the number is the
        network round trip of that request."""
        if not self.logged_in:
            return None
        if self.surface == "web":
            return self.web.ping()
        with self.ping_lock:                 # own client: independent of the poller's lock and connection
            for attempt in (0, 1):
                t = time.perf_counter()
                try:
                    self.ping_cl.private_request("direct_v2/get_presence/")
                except LIMIT_ERRORS:
                    pass                     # Instagram answered (with a refusal): the round trip is still real
                except ClientConnectionError:
                    if attempt:
                        raise
                    continue                 # a stale connection: measure again on a fresh one
                break
            wall = round((time.perf_counter() - t) * 1000)
            # The network round trip itself: from the request leaving to Instagram's reply arriving (requests'
            # own timer). The wall clock above also counts this bot's Python work (building the request, parsing
            # the answer, waiting for the interpreter while other threads run), which is not Instagram's latency.
            try:
                net = round(self.ping_cl.last_response.elapsed.total_seconds() * 1000)
                return net if 0 < net <= wall else wall
            except Exception:
                return wall

    def _keepalive(self, gen):
        """Keeps the ping connection open (no handshake inside the measured ping). Not part of any number."""
        while gen == self.poll_gen:
            time.sleep(8)
            if self.surface == "web" or self.deep_cooled:
                continue
            if self.ping_lock.acquire(blocking=False):
                try:
                    self.ping_cl.private_request("direct_v2/get_presence/")
                except Exception:
                    pass
                finally:
                    self.ping_lock.release()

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
            self.stop_unfollow()      # deep sleep means nothing runs, /stopall alone leaves unfollow going
        else:
            self.backoff = 0.0

    def send(self, thread_id, text, reply_to=None, cancelled=None, tally=None, autodelete=0, cmd=False):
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
                if cmd:
                    self.log(f"reply not sent (cancelled={bool(cancelled and cancelled())}, deep_cooled={self.deep_cooled})", "⚠️")
                return sent
            cl, lk = self._pick_cmd() if cmd else self._pick_free()
            with lk:
                if cancelled and cancelled():
                    return sent
                tag = tally.take() if tally else None
                try:
                    sent = self._send_once(part + (tag or ""), thread_id, reply_to, cl, cancelled)
                    if cmd:
                        self.log(f"reply sent via {self.surface}: id={getattr(sent, 'id', sent)}", "✉️")
                except LIMIT_ERRORS as e:
                    if cmd:
                        self.log(f"reply failed: {type(e).__name__}: {str(e)[:500]}", "❌")
                    if tally:
                        tally.undo()
                    self._note_send_limit(e)
                    return sent
                except Exception:
                    if tally:
                        tally.undo()
                    raise
            if autodelete and sent is not None and getattr(sent, "id", None):
                self.delete_later(thread_id, sent.id, autodelete)
        return sent

    def _send_once(self, text, thread_id, reply_to, cl=None, cancelled=None):
        """Send on the current surface; on a block hop to the other surface and retry a few times.
        Raises the last limit error only when every try failed."""
        last = None
        for attempt in range(config.SEND_RETRIES):
            if attempt:
                end = time.time() + config.RETRY_SECS
                while time.time() < end:                  # cancel-aware wait: a stop command ends it at once
                    if cancelled and cancelled():
                        raise last
                    time.sleep(0.1)
            if cancelled and cancelled():
                if last:
                    raise last
                return None
            try:
                if self.surface == "web":
                    return self.web.direct_send(text, thread_ids=[int(thread_id)], reply_to_message=reply_to)
                if time.time() < self._mqtt_until:          # HTTP sends were blocked a moment ago: go straight to the realtime path
                    mid = self._mqtt_send(thread_id, text, reply_to)
                    if mid:
                        return mid
                try:
                    return (cl or self.cl).direct_send(text, thread_ids=[int(thread_id)], reply_to_message=reply_to)
                except BLOCK as e:
                    self._note_send_limit(e)
                    mid = self._mqtt_send(thread_id, text, reply_to, first=True)
                    if mid:
                        return mid
                    if not self._web_ok():
                        raise
                    self._switch_surface("web", e)
                    return self.web.direct_send(text, thread_ids=[int(thread_id)], reply_to_message=reply_to)
            except BLOCK as e:
                last = e
                self._note_send_limit(e)
                self._switch_surface()
        raise last

    def _mqtt_send(self, thread_id, text, reply_to, first=False):
        """Fallback sender: the realtime connection (what the real app sends through). Returns a message-like object
        or None when it is not available / failed, so the caller carries on with its normal handling."""
        rt = self.rt
        if not (config.MQTT_SEND and rt and rt.connected):
            return None
        try:
            mid = rt.send_text(thread_id, text, reply_to)
        except TimeoutError:
            # It went out, only the answer is missing. Instagram has most likely delivered it, so sending it again
            # would post it twice.
            self.log("no answer to a send, not sending it again", "⚠️")
            self._mqtt_until = time.time() + config.MQTT_STICKY_SECS
            return SimpleNamespace(id=None)
        except Exception as ex:
            self._mqtt_fails += 1
            if self._mqtt_fails in (1, 5) or self._mqtt_fails % 50 == 0:
                self.log(f"send over realtime failed ({self._mqtt_fails}): {type(ex).__name__}: {str(ex)[:120]}", "⚠️")
            self._mqtt_until = 0.0
            return None
        if first or time.time() >= self._mqtt_until:
            self.log("HTTP send blocked: sending over the realtime connection instead", "🔀")
        self._mqtt_until = time.time() + config.MQTT_STICKY_SECS      # keep using it, retry HTTP after this
        self._mqtt_fails = 0
        return SimpleNamespace(id=mid)

    def delete_later(self, thread_id, message_id, secs):
        """Auto-delete removed: the bot never deletes messages."""
        return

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
            "medspam": sum(1 for k in self.tasks if k[0] == "medspam" and here(k[1])),
            "chod": sum(1 for k in self.chod if here(k[0])),
            "chod1": sum(1 for k in self.chod1 if here(k)),
            "theme": sum(1 for k in self.tasks if k[0] == "theme" and here(k[1])),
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

    STATE_DICTS = ("nclocks", "pfplocks", "swipe1", "swipe2", "beef1", "beef2", "beef3", "chod", "chod1", "sreact", "react")

    # ------------------------------------------------------------ tasks that survive a restart
    def _tasks_file(self):
        return os.path.join(self.dir, "tasks.pickle")

    def save_tasks(self):
        if not (self._persist and self.dir and os.path.isdir(self.dir)):
            return
        with self._persist_lock:
            try:
                paused = self.paused
                blob = pickle.dumps({
                    "dicts": {n: dict(getattr(self, n)) for n in self.STATE_DICTS},
                    "specs": {k: self.specs[k] for k in list(self.task_defs) if k in self.specs},
                    "paused": paused and {n: paused[n] for n in self.STATE_DICTS + ("specs",)}})
                if blob == self._persisted:
                    return
                tmp = self._tasks_file() + ".tmp"
                with open(tmp, "wb") as f:
                    f.write(blob)
                os.replace(tmp, self._tasks_file())
                self._persisted = blob
            except Exception as ex:          # e.g. a dict changed while being copied: the next round gets it
                print(f"could not save tasks: {type(ex).__name__}: {ex}", flush=True)

    def freeze_tasks(self):
        """Keep the saved tasks as they are now: what is stopped after this is not forgotten."""
        self.save_tasks()
        self._persist = False

    def load_tasks(self):
        """Start again whatever was running, then keep the file up to date."""
        try:
            if os.path.exists(self._tasks_file()):
                with open(self._tasks_file(), "rb") as f:
                    saved = pickle.load(f)
                for key, spec in saved["specs"].items():
                    self._replay(spec)
                for name in self.STATE_DICTS:
                    getattr(self, name).update(saved["dicts"].get(name, {}))
                if saved["paused"]:
                    self.paused = {"defs": {}, **saved["paused"]}
                for tid in list(self.nclocks):
                    self._lock_poke(tid)
                n = len(self.tasks) + sum(len(getattr(self, d)) for d in self.STATE_DICTS)
                if n:
                    self.log(f"resumed {n} task(s) after the restart", "▶️")
        except Exception as ex:
            self.log(f"could not load saved tasks: {type(ex).__name__}: {str(ex)[:200]}", "❌")
        self._persist = True

        def saver():
            while self._persist and self.logged_in:
                self.save_tasks()
                time.sleep(2)
        threading.Thread(target=saver, daemon=True).start()

    def _replay(self, spec):
        self._tl.replay = spec
        try:
            self._command(spec["th"], spec["m"], spec["text"], spec["users"], spec["is_owner"])
        except Exception as ex:
            self.log(f"could not resume {spec['text'][:40]!r}: {type(ex).__name__}: {str(ex)[:120]}", "❌")
        finally:
            self._tl.replay = None

    def _snapshot(self):
        snap = {"defs": dict(self.task_defs),
                "specs": {k: self.specs[k] for k in list(self.task_defs) if k in self.specs}}
        for name in self.STATE_DICTS:
            snap[name] = dict(getattr(self, name))
        return snap

    @staticmethod
    def _snap_count(snap):
        return len(set(snap["defs"]) | set(snap["specs"])) + sum(len(snap[n]) for n in Engine.STATE_DICTS)

    def pause(self):
        """/stop: stop this account's tasks but remember them, so /start can run the same ones again."""
        snap = self._snapshot()
        if self.paused:                                   # pausing twice keeps what was already paused
            snap["defs"] = {**self.paused["defs"], **snap["defs"]}
            snap["specs"] = {**self.paused["specs"], **snap["specs"]}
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
        self.specs.update(snap["specs"])
        for key, spec in snap["specs"].items():
            if key not in snap["defs"]:               # paused before a restart: run the command again
                self._replay(spec)
        for tid in list(self.nclocks):
            self._lock_poke(tid)
        return self._snap_count(snap)

    def stopall(self, forget=True):
        n = len(self.tasks) + len(self.nclocks) + len(self.pfplocks) + len(self.swipe1) + len(self.swipe2) + len(self.beef1) + len(self.beef3) + len(self.beef2) + len(self.chod) + len(self.chod1) + len(self.sreact) + len(self.react)
        if forget:                                        # an explicit stop also drops anything /start could bring back
            self.paused = None
        if self.tasks:
            self.log(f"stopall: stopping {', '.join(str(k[0]) for k in self.tasks)} (called from {traceback.extract_stack()[-2].name})", "🛑")
        for ev in list(self.tasks.values()):
            ev.set()
        self.tasks.clear()
        self.task_defs.clear()
        self.nclocks.clear()
        self.pfplocks.clear()
        self.swipe1.clear()
        self.swipe2.clear()
        self.beef1.clear()
        self.beef3.clear()
        self.beef2.clear()
        self.chod.clear()
        self.chod1.clear()
        self.sreact.clear()
        self.react.clear()
        self.save_tasks()
        return n

    def stopchat(self, tid, kind=None, uid=None):
        """Stop running commands in ONE chat only. kind: swipe/swipe1/attack/nclock (None = all of them)."""
        n = 0
        if kind == "unfollow":
            return 1 if self.stop_unfollow() else 0
        if kind == "warmup":
            return 1 if self.stop_warmup() else 0
        for key in list(self.tasks):
            k, ktid = key[0], key[1]
            if ktid != tid or kind not in (None, k):
                continue
            if uid is not None and not (k in ("attack", "swipe1") and key[2] == uid):
                continue
            self.tasks.pop(key).set()
            self.task_defs.pop(key, None)
            self.log(f"stopped {k} in chat {str(tid)[-6:]} by a stop command", "🛑")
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
        if kind in (None, "autobeef1"):
            for key in list(self.beef1):
                if key[0] == tid and uid in (None, key[1]):
                    del self.beef1[key]
                    n += 1
        if kind in (None, "autobeef3"):
            for key in list(self.beef3):
                if key[0] == tid and uid in (None, key[1]):
                    del self.beef3[key]
                    n += 1
        if kind in (None, "autobeef2") and uid is None and self.beef2.pop(tid, None) is not None:
            n += 1
        if kind in (None, "chod"):
            for key in list(self.chod):
                if key[0] == tid and uid in (None, key[1]):
                    del self.chod[key]
                    n += 1
        if kind in (None, "chod1") and uid is None and self.chod1.pop(tid, None) is not None:
            n += 1
        if kind in (None, "nclock") and uid is None and self.nclocks.pop(tid, None) is not None:
            n += 1
        if kind in (None, "nopfp") and uid is None and self.pfplocks.pop(tid, None) is not None:
            n += 1
        self.save_tasks()
        return n

    def _start(self, key, fn, workers=None, tid=None):
        if key in self.tasks:
            self.tasks[key].set()
        ev = PacedEvent()
        self.tasks[key] = ev
        self.task_defs[key] = (fn, workers, tid)
        n = workers or max(1, min(30, int(self.state.data.get("workers", config.SEND_WORKERS))))   # follows /setworkers
        alive = [n]

        def run(i):
            self._wk.idx = i
            last_log = 0.0
            try:
                while not ev.is_set():
                    try:
                        fn(ev)
                        break
                    except Exception as e:      # never stop on an error: try again until a stop command
                        if time.time() - last_log > 15:
                            last_log = time.time()
                            self.log(f"task {key[0]} error, carrying on: {type(e).__name__}: {str(e)[:200]}", "⚠️")
                        threading.Event.wait(ev, config.RETRY_SECS)
            finally:
                alive[0] -= 1
                if alive[0] == 0 and self.tasks.get(key) is ev:
                    self.tasks.pop(key, None)
                    self.task_defs.pop(key, None)
        # All workers of a task fire together (messages don't bother Instagram). Only !nc spaces its renames.
        base = self.account_offset()          # several hosted accounts: each starts ACCOUNT_GAP after the previous one
        for i in range(n):
            off = base                    # all workers of a task start together (only !nc spaces its renames, via its own gate)
            threading.Thread(target=lambda off=off, i=i: (threading.Event.wait(ev, off), ev.anchor(), run(i)), daemon=True).start()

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

    def _poll_lane(self, gen, cl, offset):
        """Extra, lightweight inbox checker (app surface only). Errors and limits are left to the main poller;
        a lane just slows down with the shared backoff. Messages are de-duplicated by _thread via self.seen."""
        time.sleep(offset)
        while gen == self.poll_gen:
            try:
                if self.surface != "app" or self.deep_cooled or self.backoff > 0.5 or self._rt_healthy():
                    time.sleep(1.0)
                    continue
                self._poll_wait()
                threads = self.fast_threads(cl=cl)
                with self._proc_lock:
                    for th in threads:
                        self._thread(th)
            except (ClientThrottledError, RateLimitError, PleaseWaitFewMinutes, ClientForbiddenError) as e:
                self._note_limit(e)
            except Exception:
                time.sleep(2)

    def _poll(self, gen):
        bad = 0
        bad_since = 0.0
        # Spread accounts out so they don't all hit the CPU/network at the same instant.
        time.sleep(random.uniform(0, 0.3))
        while gen == self.poll_gen:
            if self.deep_cooled:
                time.sleep(2)
                continue
            if self._rt_only():                 # push mode: the inbox is not requested at all
                time.sleep(1)
                continue
            self._poll_wait()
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
                bad, bad_since = 0, 0.0
                self.backoff = max(0.0, self.backoff * 0.6)     # limits easing off
                with self._proc_lock:
                    for th in threads:
                        self._thread(th)
            except (ClientThrottledError, RateLimitError, PleaseWaitFewMinutes, ClientForbiddenError) as e:
                if gen == self.poll_gen:
                    self._note_limit(e)                          # no sleep-and-stop: just poll slower
            except LoginRequired as e:
                self._restriction_alert(e)
                bad += 1
                bad_since = bad_since or time.time()
                # one "login required" is often a hiccup: only a long unbroken streak counts as a real logout,
                # and even then the saved session is KEPT (/host @name brings it back) instead of being deleted.
                if bad >= 20 and time.time() - bad_since > 600 and gen == self.poll_gen:
                    name = self.username
                    self.freeze_tasks()
                    self.stopall()
                    self._rt_stop()
                    self.poll_gen += 1
                    self.notify(f"@{name}: Instagram has rejected the session for 10 minutes straight. I paused it and kept "
                                f"the saved session; use /host @{name} to try again or /login with a fresh sessionid.")
                    return
                time.sleep(5)
            except Exception as e:
                if type(e).__name__ in self.RESTRICTION_TEXT:
                    self._restriction_alert(e)
                traceback.print_exc()
                self.log(f"poll error: {type(e).__name__}: {e}", "❌")
                time.sleep(1)

    def _thread(self, th):
        tid = th.id
        msgs = sorted(th.messages, key=lambda m: m.timestamp.timestamp())
        users = {str(u.pk): u.username for u in th.users}
        for m in msgs:
            if m.user_id:
                self.latest[(tid, str(m.user_id))] = m
        self._titles[tid] = th.thread_title or self._titles.get(tid, "")
        for m in msgs:
            self._msgcache[m.id] = m
        while len(self._msgcache) > 8000:
            self._msgcache.popitem(last=False)
        new = [m for m in msgs if m.id not in self.seen]
        if new and any(m.timestamp.timestamp() >= self.start_ts - 2 for m in new):
            self.last_activity = time.time()
            # a fresh message the poll found with no push shortly before it: realtime is not delivering
            if self._rt_healthy() and time.time() - self.rt.last_event > 4:
                self._rt_miss += 1
                if self._rt_miss >= 2:
                    self._rt_miss = 0
                    # the push connection is up but not delivering: restart it (realtime stays the main path)
                    self.log("realtime missed messages: reconnecting the push connection", "⚠️")
                    threading.Thread(target=self._rt_start, args=(self.cl,), daemon=True).start()
        for m in msgs:
            self.seen.add(m.id)
        # name lock: only tell the keeper; it does the renaming (one at a time)
        want = self.nclocks.get(tid)
        if want is not None and th.thread_title and th.thread_title != want:
            self._lock_seen[tid] = th.thread_title
            self._lock_poke(tid)
        # Fast path: cancel running tasks the instant a stop command is seen, before any reply/lookup that could
        # wait behind busy sender connections. The normal handler below then reports and cleans up.
        for m in new:
            try:
                if m.timestamp.timestamp() < self.start_ts - 2:
                    continue
                t = (m.text or "").strip().lower()
                parts = t.split()
                if not parts or len(parts) > 2:
                    continue
                if parts[0] == "!stopall" and len(parts) == 1:
                    kind = None
                elif parts[0].startswith("-") and parts[0][1:] in STOP_KINDS:
                    kind = parts[0][1:]
                else:
                    continue
                suid = str(m.user_id)
                sname = users.get(suid) or (self.username if suid == self.owner_pk else "")
                if not (suid == self.owner_pk or m.is_sent_by_viewer or self._is_ig_admin(sname)):
                    continue
                fuid = None
                if len(parts) == 2:                       # -attack @user / -swipe1 @user / -react @user
                    if kind not in ("swipe1", "attack", "react", "autobeef1", "autobeef3", "chod"):
                        continue
                    fuid = self._uid_of(users, parts[1])
                    if not fuid:
                        continue
                if kind == "react" and fuid is None:
                    continue                              # bare -react works on a replied-to message: normal handler
                if kind == "create":
                    continue
                # Stop everything of that kind right now (tasks, swipe1/2, react, locks); the normal handler
                # below only reports the result using this count.
                self._fast_n[str(m.id)] = self.stopchat(tid, kind, fuid)
            except Exception:
                pass
        def _is_stop(m):
            t = (m.text or "").strip().lower()
            return t.startswith("!stopall") or t.startswith("!stopbot") or (
                t.startswith("-") and t[1:].split(" ")[0] in STOP_KINDS)
        new.sort(key=lambda m: 0 if _is_stop(m) else 1)     # stop commands are handled before anything else (stable sort)
        for m in new:
            if m.timestamp.timestamp() < self.start_ts - 2:
                continue
            if tid in self.pfplocks and (str(m.id) in ACTION_DESC or self._is_photo_change(m)):
                hit = self._is_photo_change(m)
                self.log(f"nopfp saw event in chat {tid}: type={m.item_type} text={ACTION_DESC.get(str(m.id))!r} "
                         f"-> {'photo change' if hit else 'ignored'}", "🖼")
                if hit:
                    self._remove_photo(tid)
            txt = (m.text or "").lstrip()
            if txt[:1] in ("!", "-"):
                # Commands run in their own thread: a slow reply (ping, menu, status) no longer stalls the inbox
                # poller, so the next message is picked up right away.
                threading.Thread(target=self._message_safe, args=(th, m, users), daemon=True).start()
            else:
                self._message(th, m, users)

    def _message_safe(self, th, m, users):
        try:
            self._message(th, m, users)
        except Exception as e:
            self.log(f"message handler failed: {type(e).__name__}: {e}", "❌")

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

    def _pick(self):
        """The sender connection for this thread. A task worker always gets the same one (worker i -> sender i),
        so workers never wait on each other's connection lock and never bunch up; other threads rotate."""
        snd = self.senders
        i = getattr(self._wk, "idx", None)
        return snd[(next(self._rr) if i is None else i) % len(snd)]

    def _pick_cmd(self):
        """A connection reserved for utility commands (never shared with running tasks)."""
        # Every command gets a connection of its own: when all are busy a new one is added (up to CMD_POOL_MAX)
        # and kept for the next command, so commands sent together never wait on each other.
        for cl, lk in list(self.cmd_senders):
            if not lk.locked():
                return cl, lk
        with self._cmd_grow:
            for cl, lk in list(self.cmd_senders):
                if not lk.locked():
                    return cl, lk
            if len(self.cmd_senders) < config.CMD_POOL_MAX:
                pair = (self._clone(self._base), threading.Lock())
                self.cmd_senders = self.cmd_senders + [pair]
                return pair
        return self.cmd_senders[next(self._rr) % len(self.cmd_senders)]

    def _pick_free(self):
        """A sender whose lock is free right now (so a reply never waits behind a busy rename/spam worker);
        task workers keep their own sender, everything else takes the first idle one, else rotates."""
        if getattr(self._wk, "idx", None) is not None:
            return self._pick()
        snd = self.senders
        for cl, lk in snd:
            if not lk.locked():
                return cl, lk
        return snd[next(self._rr) % len(snd)]

    def set_workers(self, n):
        """Resize this account's pool of parallel senders (applies immediately)."""
        cur = self.senders
        if n <= len(cur):
            self.senders = cur[:n]
        else:
            self.senders = cur + [(self._clone(self._base), threading.Lock()) for _ in range(n - len(cur))]
        # running swipe / attack tasks switch to the new number at once; their counters carry on
        for key, (fn, workers, tid) in list(self.task_defs.items()):
            if workers is None:
                self._start(key, fn, None, tid)

    def _title(self, tid, title, cl=None):
        """Rename a group. cl = the sender connection to use (its own, so parallel renames really run in
        parallel instead of all queueing on the shared polling client); on a block, hop to the web surface."""
        if self.surface == "web":
            return self.web.direct_thread_update_title(int(tid), title)
        if cl is None:
            with self.api:
                return self.cl.direct_thread_update_title(int(tid), title)
        # A failed rename must NOT move the whole account to another surface: Instagram rejects renames
        # much more often than messages, and the web/iPhone surfaces can be broken, which then stops the
        # account from reading its inbox (commands stop working). The nc loop just retries.
        return cl.direct_thread_update_title(int(tid), title)

    def _lock_poke(self, tid):
        """Wake this chat's name-lock keeper (start it if it is not running)."""
        with _LOCK_GUARD:
            ev = self._lock_keepers.get(tid)
            if ev is None:
                ev = self._lock_keepers[tid] = threading.Event()
                threading.Thread(target=self._lock_keeper, args=(tid, ev), daemon=True).start()
        ev.set()

    def _lock_keeper(self, tid, ev):
        """One per locked chat, so only one rename is ever in flight. Runs until the lock is removed."""
        fails, last_log = 0, 0.0
        while True:
            poked = ev.wait(config.NCLOCK_CHECK)
            ev.clear()
            with _LOCK_GUARD:
                want = self.nclocks.get(tid)
                if want is None or not self.logged_in:
                    self._lock_keepers.pop(tid, None)
                    return
            if self.deep_cooled:
                continue
            try:
                self._lock_fix(tid, want, poked and not fails, fails)
                fails = 0
            except Exception as e:
                fails += 1
                if time.time() - last_log > 15:
                    last_log = time.time()
                    self.log(f"name lock rename failed, retrying: {type(e).__name__}: {str(e)[:120]}", "⚠️")
                time.sleep(config.NCLOCK_RETRY)
                ev.set()

    def _fetch_title(self, tid):
        with self.rx_lock:
            return self.rx_cl.private_request(f"direct_v2/threads/{tid}/",
                                              params={"visual_message_return_type": "unseen", "limit": 1})["thread"].get("thread_title")

    def _lock_fix(self, tid, want, poked, fails=0):
        """Put the locked name back with exactly ONE rename request."""
        with _LOCK_GUARD:
            shared = _LOCK_SHARED.setdefault(tid, {"mutex": threading.Lock(), "at": 0.0})
        with shared["mutex"]:
            current = self._lock_seen.get(tid)
            # A fresh push is trusted as it is (fastest). Otherwise, and right after any account renamed (the news may
            # be old, or another hosted account already fixed it), look the real name up first.
            if not poked or time.time() - shared["at"] < config.NCLOCK_CHECK:
                try:
                    current = self._fetch_title(tid)
                except Exception:
                    if not poked and not fails:
                        return
            if current is None or current == want:
                return
            snd = self.cmd_senders + self.senders
            cl, lk = self._pick_cmd() if not fails else snd[fails % len(snd)]
            with lk:
                if self.nclocks.get(tid) != want:          # unlocked or changed while waiting
                    return
                if self._title(tid, want, cl) is False:
                    raise RuntimeError("Instagram refused the rename")
            shared["at"] = time.time()
            self._lock_seen[tid] = want
            raw = self._rt_threads.get(tid)
            if raw is not None:
                raw["thread_title"] = want

    def _theme(self, tid, theme_id, cl=None):
        """Set a group's theme through Instagram's private thread endpoints. Instagram's real call is not public
        (the app changes themes over its realtime connection), so several likely endpoints are tried; the first
        that answers is remembered. If none works, the error names every endpoint with what Instagram said."""
        order = list(THEME_ENDPOINTS)
        good = getattr(self, "_theme_ep", None)
        if good in order:
            order = [good]                      # a working one is kept; the others are not tried again
        errs = []
        for ep in order:
            path = ep.format(tid=int(tid))
            data = {"theme_id": theme_id, "thread_theme_id": theme_id, "thread_id": str(tid),
                    "use_unified_inbox": "true", "_uuid": self.owner_pk or ""}
            try:
                if self.surface == "web":
                    r = self.web.private_request(path, data=data)
                else:
                    r = (cl or self.cl).private_request(path, data=data)
                self._theme_ep = ep
                return r
            except BLOCK:
                raise
            except Exception as e:
                errs.append(f"{ep.split('/')[-2]}: {type(e).__name__} {str(e)[:60]}")
                if not isinstance(e, ClientNotFoundError):
                    raise                        # a real answer from Instagram (not "no such endpoint"): report it as is
        raise ThemeUnsupported("Instagram has no HTTP endpoint for changing a group theme (every route answered 404). "
                               "The app does it over its realtime connection, which this bot does not speak.")

    # ------------------------------------------------------------ !unfollow
    def unfollow_running(self):
        return self.unfollow_ev is not None and not self.unfollow_ev.is_set()

    def stop_unfollow(self):
        """Stop the running unfollow job. True if there was one."""
        if self.unfollow_running():
            self.unfollow_ev.set()
            return True
        return False

    def unfollow_status(self):
        st = self.unfollow_stats
        if not st:
            return f"@{self.username}: no unfollow job."
        left = "running" if self.unfollow_running() else "stopped/finished"
        mins = max(1, int((time.time() - st["started"]) / 60))
        return f"@{self.username}: unfollow {left}, {st['done']} unfollowed, {st['failed']} failed, {mins} min."

    def start_unfollow(self, report):
        """Slowly unfollow everyone this account follows, UNFOLLOW_PER_HOUR per hour (with random spacing so it is
        not a fixed beat). report(text) is called with progress. Returns a one-line answer."""
        if not self.cl or self.deep_cooled:
            return f"@{self.username}: account is not active."
        if self.unfollow_running():
            return f"@{self.username}: already unfollowing ({self.unfollow_stats['done']} done)."
        ev = threading.Event()
        self.unfollow_ev = ev
        self.unfollow_stats = {"done": 0, "failed": 0, "started": time.time()}
        threading.Thread(target=self._unfollow_loop, args=(ev, report), daemon=True).start()
        per = max(1, config.UNFOLLOW_PER_HOUR)
        return f"@{self.username}: unfollowing started, about {per}/hour. Stop with -unfollow or /stopunfollow @{self.username}."

    def _unfollow_next_batch(self, skip):
        """Up to 100 accounts still followed (never the ones that failed before). Unfollowed ones vanish from the
        list, so the first page is always fresh; failed ones are skipped by paging on."""
        max_id = ""
        for _ in range(5):
            with self.api:
                users, max_id = self.cl.user_following_v1_chunk(self.owner_pk, 100, max_id)
            fresh = [u for u in users if str(u.pk) not in skip]
            if fresh or not max_id:
                return fresh
        return []

    def _unfollow_loop(self, ev, report):
        st = self.unfollow_stats
        gap = 3600.0 / max(1, config.UNFOLLOW_PER_HOUR)
        skip = set()
        self.log(f"unfollow started at ~{config.UNFOLLOW_PER_HOUR}/h", "➖")
        try:
            while not ev.is_set():
                try:
                    batch = self._unfollow_next_batch(skip)
                except LIMIT_ERRORS as e:
                    report(f"@{self.username}: Instagram is limiting the account ({type(e).__name__}). "
                           f"Resting {config.UNFOLLOW_LIMIT_PAUSE // 60} min, then carrying on.")
                    if ev.wait(config.UNFOLLOW_LIMIT_PAUSE):
                        break
                    continue
                except LoginRequired:
                    report(f"@{self.username}: unfollow stopped, the session is logged out.")
                    break
                except Exception as e:
                    self.log(f"unfollow list failed, retrying: {type(e).__name__}: {str(e)[:100]}", "⚠️")
                    ev.wait(5)
                    continue
                if not batch:
                    report(f"@{self.username}: unfollow finished. {st['done']} unfollowed, {st['failed']} failed.")
                    break
                for u in batch:
                    if ev.is_set():
                        break
                    try:
                        with self.api:
                            ok = self.cl.user_unfollow(u.pk)
                        if not ok:
                            raise RuntimeError("Instagram refused")
                        st["done"] += 1
                        if st["done"] % 50 == 0:
                            report(f"@{self.username}: {st['done']} unfollowed so far.")
                    except LoginRequired:
                        report(f"@{self.username}: unfollow stopped, the session is logged out.")
                        ev.set()
                        break
                    except LIMIT_ERRORS as e:
                        report(f"@{self.username}: Instagram is limiting the account ({type(e).__name__}). "
                               f"Resting {config.UNFOLLOW_LIMIT_PAUSE // 60} min, then carrying on.")
                        if ev.wait(config.UNFOLLOW_LIMIT_PAUSE):
                            break
                        continue
                    except Exception as e:
                        skip.add(str(u.pk))
                        st["failed"] += 1
                        self.log(f"unfollow @{u.username} failed: {type(e).__name__}: {str(e)[:100]}", "⚠️")
                    ev.wait(gap * random.uniform(0.75, 1.25))
        except Exception as e:
            report(f"@{self.username}: unfollow stopped on error: {type(e).__name__}: {str(e)[:120]}")
            self.log(f"unfollow died: {traceback.format_exc()[-300:]}", "❌")
        finally:
            ev.set()

    # ------------------------------------------------------------ warmup: look like a person using the app
    def warmup_running(self):
        return self.warm_ev is not None and not self.warm_ev.is_set()

    def stop_warmup(self):
        if self.warmup_running():
            self.warm_ev.set()
            return True
        return False

    def warmup_status(self):
        st = self.warm_stats
        return (f"@{self.username}: warmup {'running' if self.warmup_running() else 'off'}: {st['watched']} reels watched, "
                f"{st['liked']} liked, {st['cycles']} rounds (each round about {config.WARMUP_REELS} reels and "
                f"{config.WARMUP_LIKES} likes per {config.WARMUP_CYCLE_SECS // 60} min).")

    def start_warmup(self, first_delay=0.0):
        """Every WARMUP_CYCLE_SECS: open the reels feed, watch WARMUP_REELS reels one by one (random watch time) and like
        WARMUP_LIKES of them. It runs on its own connection so it never slows commands, and rests when Instagram limits the account."""
        if not self.cl or self.deep_cooled:
            return f"@{self.username}: account is not active."
        if self.warmup_running():
            return self.warmup_status()
        ev = threading.Event()
        self.warm_ev = ev
        threading.Thread(target=self._warmup_loop, args=(ev, first_delay), daemon=True).start()
        return (f"@{self.username}: warmup started: about {config.WARMUP_REELS} reels watched and {config.WARMUP_LIKES} liked "
                f"every {config.WARMUP_CYCLE_SECS // 60} min. Stop with -warmup.")

    def _warmup_loop(self, ev, first_delay):
        try:
            cl = self._clone(self._base)
        except Exception as e:
            self.log(f"warmup could not start: {type(e).__name__}: {str(e)[:120]}", "⚠️")
            return
        st = self.warm_stats
        if first_delay and ev.wait(first_delay):
            return
        n, likes, cycle = config.WARMUP_REELS, config.WARMUP_LIKES, float(config.WARMUP_CYCLE_SECS)
        while not ev.is_set():
            t0 = time.time()
            if self.deep_cooled or self.cooling_active():
                if ev.wait(60):
                    break
                continue
            try:
                reels = []
                for feed in ("explore_reels", "reels"):
                    try:
                        reels = (cl.explore_reels(amount=n) if feed == "explore_reels"
                                 else cl.reels_timeline_media("reels", amount=n)) or []
                    except LIMIT_ERRORS:
                        raise
                    except Exception as e:
                        self.log(f"warmup {feed} failed: {type(e).__name__}: {str(e)[:100]}", "⚠️")
                    if reels:
                        break
                reels = list(reels)[:n]
                like_at = set(random.sample(range(len(reels)), min(likes, len(reels)))) if reels else set()
                slot = cycle / max(1, n)
                for i, r in enumerate(reels):
                    if ev.is_set():
                        break
                    ts = time.time()
                    try:
                        cl.media_seen([str(r.pk)])
                    except LIMIT_ERRORS:
                        raise
                    except Exception:
                        pass
                    st["watched"] += 1
                    if i in like_at:
                        if ev.wait(random.uniform(3, 8)):      # a person likes after watching a little
                            break
                        try:
                            if cl.media_like(str(r.pk)):
                                st["liked"] += 1
                        except LIMIT_ERRORS:
                            raise
                        except Exception as e:
                            self.log(f"warmup like failed: {type(e).__name__}: {str(e)[:100]}", "⚠️")
                    # watching takes about one slot (random), so the reels are spread over the whole cycle
                    left = slot * random.uniform(0.7, 1.2) - (time.time() - ts)
                    if left > 0 and ev.wait(left):
                        break
                st["cycles"] += 1
            except LoginRequired:
                self.log("warmup stopped: the session is logged out", "⚠️")
                break
            except LIMIT_ERRORS as e:
                self.log(f"warmup: Instagram is limiting the account ({type(e).__name__}), resting 30 min", "🧊")
                if ev.wait(1800):
                    break
                continue
            except Exception as e:
                self.log(f"warmup error: {type(e).__name__}: {str(e)[:120]}", "⚠️")
            rest = cycle - (time.time() - t0)
            if rest > 0 and ev.wait(rest):
                break
        ev.set()

    def cooling_active(self):
        return False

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

    def fetch_pfp(self, uname):
        """Full-size profile picture of @uname as bytes (kept in memory, never written to disk)."""
        import requests
        uname = uname.lstrip("@")
        with self.api:
            pk = self.cl.user_id_from_username(uname)
            info = self.cl.private_request(f"users/{pk}/info/").get("user", {})
        urls = [u for u in ((info.get("hd_profile_pic_url_info") or {}).get("url"), info.get("profile_pic_url")) if u]
        if not urls:
            raise RuntimeError("no profile picture found")
        for attempt in range(6):                 # Instagram's image storage times out now and then (500/502): keep trying
            for url in urls:                     # full size first, then the standard one
                try:
                    r = requests.get(url, timeout=20)
                    if r.status_code == 200 and r.content:
                        return r.content
                except requests.RequestException:
                    pass
            time.sleep(2)
        raise RuntimeError("Instagram's image storage is timing out for this picture, try again in a minute")

    def _tg_document(self, chat_id, data, name, caption):
        import requests
        r = requests.post(f"https://api.telegram.org/bot{config.BOT_TOKEN}/sendDocument",
                          data={"chat_id": chat_id, "caption": caption},
                          files={"document": (name, data, "image/jpeg")}, timeout=60).json()
        if not r.get("ok"):
            raise RuntimeError(f"Telegram refused the picture: {r.get('description', '?')}")

    def send_pfp_telegram(self, uname, chat_id):
        """Download @uname's profile picture and send it to a Telegram chat with the main bot."""
        uname = uname.lstrip("@")
        self._tg_document(chat_id, self.fetch_pfp(uname), f"{uname}.jpg", f"@{uname}")

    @staticmethod
    def _post_reply(s, endpoint, data, reply_to):
        """Broadcast an attachment (voice / photo) as a reply to `reply_to`. The library's own calls have no reply
        option, so these are the same requests with the reply fields added; if Instagram refuses the reply form
        the attachment goes out as a plain message instead."""
        from instagrapi.extractors import extract_direct_message
        rid = getattr(reply_to, "id", None)
        if rid:
            data = dict(data, replied_to_action_source="swipe", replied_to_item_id=str(rid),
                        replied_to_client_context=getattr(reply_to, "client_context", None) or "")
        try:
            res = s.private_request(endpoint, data=s.with_default_data(data), with_signature=False)
        except Exception:
            if not rid:
                raise
            for k in ("replied_to_action_source", "replied_to_item_id", "replied_to_client_context"):
                data.pop(k, None)
            res = s.private_request(endpoint, data=s.with_default_data(data), with_signature=False)
        return extract_direct_message(res["payload"])

    def _send_voice(self, tid, path, reply_to=None):
        """Send an .m4a as a voice message, as a reply to `reply_to`."""
        import random
        from json import dumps
        from pathlib import Path
        cl, lk = self._pick_cmd()
        with lk:
            audio = Path(path).read_bytes()
            upload_id = str(int(time.time() * 1000))
            media_id = cl._voice_rupload(audio, upload_id, random.randint(-(2 ** 31), 2 ** 31 - 1))
            token = cl.generate_mutation_token()
            data = {
                "action": "send_item", "thread_ids": dumps([int(tid)]), "send_attribution": "inbox",
                "client_context": token, "attachment_fbid": str(media_id), "device_id": cl.android_device_id,
                "mutation_token": token, "_uuid": cl.uuid,
                "waveform": dumps([round(random.uniform(0.2, 0.95), 3) for _ in range(70)]),
                "waveform_sampling_frequency_hz": "10", "upload_id": upload_id, "offline_threading_id": token,
            }
            return self._post_reply(cl, "direct_v2/threads/broadcast/voice_attachment/", data, reply_to)

    def _send_photo(self, tid, path, reply_to=None):
        """Send an image file as a photo message, as a reply to `reply_to`."""
        from json import dumps
        from instagrapi.image_util import prepare_image
        cl, lk = self._pick_cmd()
        with lk:
            photo_bytes, _ = prepare_image(str(path), max_side=1080)
            media_id = cl._photo_rupload(photo_bytes, f"fb_uploader_{int(time.time() * 1000)}")
            token = cl.generate_mutation_token()
            data = {
                "action": "send_item", "is_x_transport_forward": "false", "is_shh_mode": "0",
                "thread_ids": dumps([int(tid)]), "send_attribution": "inbox", "client_context": token,
                "attachment_fbid": str(media_id), "device_id": cl.android_device_id, "mutation_token": token,
                "_uuid": cl.uuid, "allow_full_aspect_ratio": "true", "btt_dual_send": "false",
                "is_ae_dual_send": "false", "offline_threading_id": token,
            }
            return self._post_reply(cl, "direct_v2/threads/broadcast/photo_attachment/", data, reply_to)

    def _send_ai(self, tid, question, context, reply_to):
        """!ai <question>: ask Claude, reply with the answer (split into several messages if it is long)."""
        try:
            answer = ai.ask(question, context)
            self.log(f"!ai {question[:80]!r} -> {len(answer)} chars", "🤖")
            self.send(tid, answer, reply_to=reply_to, cmd=True)
        except Exception as e:
            self.log(f"!ai failed: {type(e).__name__}: {str(e)[:200]}", "❌")
            self.send(tid, f"ai failed: {str(e)[:120]}", reply_to=reply_to, cmd=True)

    def _send_tts(self, tid, text, reply_to):
        """!tts <text>: say exactly that text as a voice note, as a reply to the command."""
        path = None
        try:
            with MEDIA_JOBS:
                path = tts.make_voice(text)
            self._send_voice(tid, path, reply_to)
        except Exception as e:
            self.log(f"!tts failed: {type(e).__name__}: {str(e)[:200]}", "❌")
            self.send(tid, f"tts failed: {str(e)[:100]}", reply_to=reply_to, autodelete=0, cmd=True)
        finally:
            if path and os.path.exists(path):
                os.remove(path)

    def _send_song(self, tid, query, reply_to):
        """!song <name>: reply "searching", find the best match, then send the audio as a reply to the command."""
        path = None
        def hint():
            try:
                self.send(tid, f"🔎 searching: {query[:60]} ...", reply_to=reply_to, cmd=True)
            except Exception:
                pass
        threading.Thread(target=hint, daemon=True).start()          # goes out while the search is already running
        try:
            with MEDIA_JOBS:
                path, title = song.fetch_song(query)
            self.log(f"!song {query!r} -> {title}", "🎵")
            self._send_voice(tid, path, reply_to)
        except Exception as e:
            self.log(f"!song failed: {type(e).__name__}: {str(e)[:200]}", "❌")
            self.send(tid, f"song failed: {str(e)[:100]}", reply_to=reply_to, autodelete=0, cmd=True)
        finally:
            if path and os.path.exists(path):
                os.remove(path)

    def _send_pfp(self, tid, uname, reply_to):
        """!pfp @user: send their full-size profile picture to the Instagram chat AND to the Telegram chat of whoever
        hosts this account. The temp file used for the Instagram upload is deleted right after."""
        import tempfile
        from pathlib import Path
        uname = uname.lstrip("@")
        try:
            data = self.fetch_pfp(uname)
        except Exception as e:
            self.log(f"!pfp @{uname} failed: {type(e).__name__}: {str(e)[:200]}", "❌")
            return self.send(tid, f"could not get @{uname}'s pfp: {str(e)[:100]}", reply_to=reply_to, autodelete=0, cmd=True)
        done, bad = [], []
        try:
            self._tg_document(self.tg_owner, data, f"{uname}.jpg", f"@{uname}")
            done.append("Telegram")
        except Exception as e:
            bad.append(f"Telegram: {str(e)[:80]}")
        path = None
        try:
            if time.time() < _IG_PHOTO_DOWN_UNTIL[0]:
                raise RuntimeError("Instagram photo upload is down, skipped")
            fd, name = tempfile.mkstemp(suffix=".jpg", prefix="pfp_")
            path = Path(name)
            with os.fdopen(fd, "wb") as f:
                f.write(data)
            self._send_photo(tid, path, reply_to)          # as a reply to the !pfp message
            done.append("Instagram")
            _IG_PHOTO_DOWN_UNTIL[0] = 0.0
        except Exception as e:
            if "skipped" not in str(e):
                _IG_PHOTO_DOWN_UNTIL[0] = time.time() + 600     # Instagram photo uploads failing: skip them for 10 minutes
            bad.append(f"Instagram: {type(e).__name__} {str(e)[:80]}")
        finally:
            if path is not None:
                try:
                    path.unlink()          # nothing stays on the server
                except OSError:
                    pass
        if bad:
            self.log(f"!pfp @{uname}: sent to {', '.join(done) or 'nowhere'}; failed: {'; '.join(bad)}", "⚠️")
            self.send(tid, f"@{uname}'s pfp sent to {', '.join(done) or 'nowhere'}. Failed: {'; '.join(bad)}",
                      reply_to=reply_to, autodelete=0, cmd=True)

    def _deny(self, tid, uid, m, word, sender=""):
        """Tell a non-admin who tried a real command that they can't (not for random '!text')."""
        if word != "stop" and word not in IG_COMMANDS:
            return
        now = time.time()
        key = (self.owner_pk, tid, uid)           # per hosted account: every account in the chat replies on its own
        with _CLAIM_LOCK:
            if now - _DENIED_AT.get(key, 0) < DENIED_COOLDOWN:
                return
            _DENIED_AT[key] = now
        self.log(f"blocked !{word} from non-admin {uid} (resolved name: {sender or 'unknown'}) in chat {tid}", "🚫")
        threading.Thread(target=lambda: self._safe_send(tid, DENIED, m), daemon=True).start()

    def _safe_send(self, tid, text, reply_to):
        """Send the 'access denied' answer on the reserved command connection (never queued behind a running task),
        and if replying to that message is refused, post it as a plain message instead."""
        try:
            self.send(tid, text, reply_to=reply_to, cmd=True)
        except Exception as e:
            try:
                self.send(tid, text, cmd=True)
            except Exception as e2:
                self.log(f"could not send access denied: {type(e2).__name__}: {str(e2)[:120]}", "❌")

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
                    if text[1:4].lower() == "gc " and self._remote(th, m, text, users, is_owner):
                        return
                    self._command(th, m, text, users, is_owner)
                except Exception as e:
                    self.log(f"command failed: {text[:100]}\n{type(e).__name__}: {e}", "❌")
                    self.send(tid, f"error: {str(e)[:80]}", reply_to=m, autodelete=0)
            else:
                self._deny(tid, uid, m, text[1:].split(" ")[0].lower(), sender)
            self._auto_replies(th, m, users)       # the target's command message is answered by swipe1 / swipe2 / beef too
            return
        if text.startswith("-") and text[1:].split(" ")[0].lower() in STOP_KINDS:
            if is_owner or self._is_ig_admin(sender):
                self.log(f"{text[:100]}\nby @{sender or uid} in chat {tid}", "⏹")
                try:
                    self._stop_command(th, text, users, m)
                except Exception as e:
                    self.log(f"command failed: {text[:100]}\n{type(e).__name__}: {e}", "❌")
                    self.send(tid, f"error: {str(e)[:80]}", reply_to=m, autodelete=0)
            else:
                self._deny(tid, uid, m, "stop")
            self._auto_replies(th, m, users)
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
        self._auto_replies(th, m, users)

    def _quotable(self, tid, m):
        """The message to quote with the swipe reply. Instagram only draws the quote when the reply carries the original's
        client_context; push messages sometimes arrive without it and the reply then goes out as a plain message. Fill it in
        from the thread when it is missing (looked up once, cached)."""
        if m is None or getattr(m, "client_context", None):
            return m
        cached = self._cc_cache.get(m.id)
        if cached is not None:
            return cached
        found = None
        try:
            with self.rx_lock:
                msgs = self.rx_cl.direct_messages(int(tid), amount=30)
            for x in msgs:
                self._msgcache.setdefault(x.id, x)
                if x.id == m.id:
                    found = x
                    break
        except Exception as e:
            self.log(f"could not look up the message to quote: {type(e).__name__}: {str(e)[:100]}", "⚠️")
        if found is not None and getattr(found, "client_context", None):
            self._cc_cache[m.id] = found
            while len(self._cc_cache) > 2000:
                self._cc_cache.popitem(last=False)
            return found
        return m

    def _auto_replies(self, th, m, users):
        """swipe1 / swipe2 / autobeef / react answers. Runs for EVERY message from the target, including one that is a
        command (!x or -x): a person using a command while swipe1 is on them is answered like any other message."""
        tid, uid = th.id, str(m.user_id)
        text = (m.text or "").strip()
        sender = users.get(uid) or (self.username if uid == self.owner_pk else "")
        is_owner = uid == self.owner_pk or bool(m.is_sent_by_viewer)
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
                    self._reply_retry(tid, text, reply_to=m, cancelled=lambda: tid not in self.swipe2,
                              tally=self.tallies.setdefault(("swipe2", tid), Tally()))
                except Exception as e:
                    self.notify(f"swipe2 failed: {e}")
            threading.Thread(target=go2, daemon=True).start()
        if tid in self.beef2 and not is_owner and uid not in HOSTED_PKS:
            def gob(m=m, ctx=text):
                try:
                    time.sleep(self.account_offset())
                    line = beef.pick(("b2", tid, uid), ctx)
                    if line:
                        self._reply_retry(tid, line, reply_to=m, cancelled=lambda: tid not in self.beef2,
                                  tally=self.tallies.setdefault(("autobeef2", tid), Tally()))
                except Exception as e:
                    self.notify(f"autobeef2 failed: {e}")
            threading.Thread(target=gob, daemon=True).start()
        if (tid, uid) in self.beef1 and not is_owner and uid not in HOSTED_PKS:
            def gob1(m=m, ctx=text, mention=mention):
                try:
                    time.sleep(self.account_offset())
                    line = beef.pick(("b1", tid, uid), ctx)
                    if line:
                        self._reply_retry(tid, mention + line, reply_to=m, cancelled=lambda: (tid, uid) not in self.beef1,
                                  tally=self.tallies.setdefault(("autobeef1", tid, uid), Tally()))
                except Exception as e:
                    self.notify(f"autobeef1 failed: {e}")
            threading.Thread(target=gob1, daemon=True).start()
        if (tid, uid) in self.beef3 and not is_owner and uid not in HOSTED_PKS:
            def gob3(m=m, ctx=text, mention=mention):
                try:
                    time.sleep(self.account_offset())
                    line = beef.pick(("b3", tid, uid), ctx, "long")
                    if line:
                        self._reply_retry(tid, mention + line, reply_to=m, cancelled=lambda: (tid, uid) not in self.beef3,
                                  tally=self.tallies.setdefault(("autobeef3", tid, uid), Tally()))
                except Exception as ex:
                    self.notify(f"autobeef3 failed: {ex}")
            threading.Thread(target=gob3, daemon=True).start()
        if not is_owner and uid not in HOSTED_PKS:          # !chod / !chod1: the saved Telegram texts, in order
            for store, key, kind in ((self.chod, (tid, uid), "chod"), (self.chod1, tid, "chod1")):
                counter = store.get(key)
                texts = self.state["attacks"]
                if counter is None or not texts:
                    continue

                def goc(m=m, store=store, key=key, kind=kind, text=mention + texts[next(counter) % len(texts)]):
                    try:
                        time.sleep(self.account_offset())
                        self._reply_retry(tid, text, reply_to=m, cancelled=lambda: key not in store,
                                          tally=self.tallies.setdefault((kind, tid, uid), Tally()))
                    except Exception as ex:
                        self.log(f"{kind} reply failed: {type(ex).__name__}: {str(ex)[:120]}", "⚠️")
                threading.Thread(target=goc, daemon=True).start()
        if (tid, uid) in self.swipe1 and not is_owner and uid not in HOSTED_PKS:    # one reply per new message
            def go1(text=mention + self.swipe1[(tid, uid)], m=m):
                try:
                    time.sleep(self.account_offset())
                    self._reply_retry(tid, text, reply_to=m, cancelled=lambda: (tid, uid) not in self.swipe1,
                              tally=self.tallies.setdefault(("swipe1", tid, uid), Tally()))
                except Exception as e:
                    self.notify(f"swipe1 failed: {e}")
            threading.Thread(target=go1, daemon=True).start()


    def _reply_retry(self, tid, text, reply_to=None, cancelled=None, tally=None):
        """Reply used by swipe1/swipe2/autobeef. A reply that fails (Instagram block, connection error) is tried again
        a couple of times instead of being dropped silently, and a reply that still cannot go out is logged."""
        why = "no answer"
        reply_to = self._quotable(tid, reply_to)
        for attempt in range(3):
            if (cancelled and cancelled()) or self.deep_cooled:
                return None
            try:
                sent = self.send(tid, text, reply_to=reply_to, cancelled=cancelled, tally=tally)
                if sent:
                    return sent
            except Exception as e:
                why = f"{type(e).__name__}: {str(e)[:100]}"
            if cancelled and cancelled():
                return None
            time.sleep(config.RETRY_SECS)
        self.log(f"auto reply dropped in chat {str(tid)[-6:]} after 3 tries ({why})", "⚠️")
        return None

    def _resolve_chat(self, sel):
        """A chat id, a number from the last !chats, or part of a group's name -> thread id (or None)."""
        sel = sel.strip()
        if sel.isdigit() and len(sel) > 6:
            return sel
        if sel.isdigit() and 1 <= int(sel) <= len(self._chat_list):
            return self._chat_list[int(sel) - 1]
        low = sel.lower()
        hits = [t for t, n in self._titles.items() if n and low in n.lower()]
        return hits[0] if len(hits) == 1 else None

    def _remote(self, th, m, text, users, is_owner):
        """!gc <number | name | id> <command>: run a command in ANOTHER group chat, from any chat.
        Example: !gc 2 !swipe1 @user hello      (reply-based commands need to be sent inside the target chat)."""
        tid = th.id
        reply = self._find_message(th, m.id)
        say = lambda t: self.send(tid, t, reply_to=reply, autodelete=0, cmd=True)
        body = text[4:].strip()
        sel, _, inner = body.partition(" ")
        if not sel or inner.strip()[:1] not in ("!", "-"):
            say("usage: !gc <number|name|id> !command ...   (see !chats)")
            return True
        sel_tid = self._resolve_chat(sel)
        if not sel_tid:
            say("chat not found: send !chats first, then use its number (or a unique part of its name)")
            return True
        inner = inner.strip()
        try:
            raw = self._rt_thread_raw(sel_tid)
            th2 = extract_direct_thread(copy.deepcopy(dict(raw, items=[])))
        except Exception as ex:
            say(f"could not open that chat: {type(ex).__name__}")
            return True
        users2 = {str(u.pk): u.username for u in th2.users}
        m2 = m.model_copy(update={"text": inner, "reply": None})
        self._tl.remote = True
        try:
            if inner[0] == "-":
                self._stop_command(th2, inner, users2, None)
            else:
                self._command(th2, m2, inner, users2, is_owner)
        finally:
            self._tl.remote = False
        say(f"sent to {self._titles.get(sel_tid) or sel_tid}: {inner.split()[0]}")
        return True

    def _mention_target(self, tid, users, words):
        """For commands that normally need a reply: an @username among the words works too. Returns
        (their newest message in this chat, the words without the @username) or (None, words)."""
        for i, w in enumerate(words):
            if w.startswith("@") and len(w) > 1:
                uid = self._uid_of(users, w)
                if uid and self.latest.get((tid, uid)) is not None:
                    return self.latest[(tid, uid)], words[:i] + words[i + 1:]
        return None, words

    def _find_message(self, th, msg_id):
        """Full message object (with the client_context Instagram needs to thread a reply)."""
        x = self._msgcache.get(msg_id)
        if x is not None:
            return x
        for x in th.messages:
            if x.id == msg_id:
                return x
        try:
            for x in self._cl().direct_messages(int(th.id), amount=150):
                self._msgcache.setdefault(x.id, x)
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

        cmd_msg = None if getattr(self._tl, "remote", False) else self._find_message(th, m.id)   # answer as a reply to the command message

        keep = cmd in ("menu", "ping", "status", "create", "cancel")       # these answers stay; every other answer self-deletes

        replay = getattr(self._tl, "replay", None)       # set while a saved task is being started again

        def say(t):
            if not replay:
                self.send(tid, t, reply_to=cmd_msg, autodelete=0, cmd=True)

        def remember(key, **extra):
            self.specs[key] = {"th": th, "m": m, "text": text, "users": users, "is_owner": is_owner, **extra}

        if cmd == "chats":
            groups = [t for t in self.fast_threads(limit=40, msgs=1) if t.is_group]
            for t in groups:
                self._titles[t.id] = t.thread_title or self._titles.get(t.id, "")
            self._chat_list = [t.id for t in groups]
            return say("group chats (use with !gc <number> !command):\n" + "\n".join(
                f"{i}. {self._titles.get(t) or t}" for i, t in enumerate(self._chat_list, 1)) if groups else "no group chats found")
        if cmd == "menu":
            if claim_menu(tid, m.id):
                say(IG_MENU)
        elif cmd == "ping":
            say(self.ping_text())
        elif cmd == "tts":
            if not rest:
                return say("usage: !tts <text>")
            self._send_tts(tid, rest[:1000], cmd_msg)
        elif cmd == "ai":
            if not rest:
                return say("usage: !ai <question>")
            ctx = (getattr(m.reply, "text", None) or None) if getattr(m, "reply", None) else None
            threading.Thread(target=self._send_ai, args=(tid, rest[:2000], ctx, cmd_msg), daemon=True).start()
        elif cmd == "song":
            if not rest:
                return say("usage: !song <song name>")
            self._send_song(tid, rest[:150], cmd_msg)
        elif cmd == "status":
            say("『 📊 𝗦𝗧𝗔𝗧𝗨𝗦 』\n━━━━━━━━━━━━\n" + self.status_text(tid))
        elif cmd == "stopall":
            n = self._fast_n.pop(str(m.id), None)
            if n is None:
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
        elif cmd in ("add", "dis", "admin"):
            sender = users.get(str(m.user_id)) or ""
            if not (is_owner or self._is_tg_admin(sender)):
                return say("only the hosted account or an admin added from Telegram can use this")
            if not args:
                return say(f"usage: !{cmd} @username")
            if cmd == "admin":
                if not th.is_group:
                    return say("!admin works in group chats")
                u = norm(args[0])
                pk = next((p for p, n in users.items() if norm(n) == u), None)
                if pk is None:
                    try:
                        with self.api:
                            pk = str(self.cl.user_id_from_username(u))
                    except Exception as e:
                        return say(f"could not find @{u}: {str(e)[:60]}")
                res = self._pr(f"direct_v2/threads/{tid}/add_admins/",
                               data={"_uuid": self.cl.uuid, "user_ids": json.dumps([pk])}, with_signature=False)
                return say(f"@{u} is now a group admin" if res.get("status") == "ok"
                           else f"could not make @{u} admin (is this account a group admin?)")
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
                          reply_to=cmd_msg, autodelete=0)
            threading.Thread(target=run_ab, daemon=True).start()
        elif cmd == "pfp":
            uname = (args[0] if args else "").lstrip("@")
            if not uname:
                return say("usage: !pfp @username")
            threading.Thread(target=self._send_pfp, args=(tid, uname, cmd_msg), daemon=True).start()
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
                          reply_to=cmd_msg, autodelete=0)
            threading.Thread(target=run_follow, daemon=True).start()
        elif cmd == "warmup":
            only = (args[0] if args else "").lstrip("@") or self.username
            if not claim_menu(tid, ("warmup", m.id)):
                return
            group = [e for e in list(ALL_ENGINES) if e.cl and norm(e.username) == norm(only)]
            if not group:
                return say(f"no active hosted account @{only}")
            e = group[0]
            say(e.warmup_status() if len(args) > 1 and args[1].lower() == "status" else e.start_warmup())
        elif cmd == "unfollow":
            only = (args[0] if args else "").lstrip("@") or self.username
            if not claim_menu(tid, ("unfollow", m.id)):
                return
            group = [e for e in list(ALL_ENGINES) if e.cl and norm(e.username) == norm(only)]
            if not group:
                return say(f"no active hosted account @{only}")
            e = group[0]
            if len(args) > 1 and args[1].lower() == "status":
                return say(e.unfollow_status())
            say(e.start_unfollow(lambda t: self._safe_send(tid, t, cmd_msg)))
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
            if replay:
                target, rest = replay["target"], replay["rest"]
            elif m.reply:
                target = self._find_message(th, m.reply.id)
            else:                      # no reply: "!swipe @user text" works on that person's newest message
                target, words = self._mention_target(tid, users, args)
                if target is None:
                    return say("usage: !swipe <text> as a reply, or !swipe @username <text> (they must have written in this chat)")
                rest = " ".join(words)
            if not rest:
                return say("usage: !swipe <text> (as a reply to a message, or with @username)")
            target = self._quotable(tid, target)          # make sure the reply is a real quoted (swipe) reply
            remember(("swipe", tid), target=target, rest=rest)

            tally = Tally()

            def loop(ev):
                while not ev.is_set():
                    self.send(tid, rest, reply_to=target, cancelled=ev.is_set, tally=tally)
                    ev.wait(self.delay(tid))
            self._start(("swipe", tid), loop, tid=tid)
        elif cmd == "medspam":
            # !medspam as a reply to a photo: send that photo again and again until -medspam / !stopall
            import requests, tempfile
            if replay:
                data = replay["data"]
            else:
                if not m.reply:
                    return say("usage: reply to a photo with !medspam   (stop with -medspam)")
                src = self._find_message(th, m.reply.id)
                media = getattr(src, "media", None) or getattr(m.reply, "media", None)
                url = str(getattr(media, "thumbnail_url", "") or "") if media else ""
                if media is not None and getattr(media, "video_url", None):
                    return say("medspam works with photos only (that one is a video)")
                if not url:
                    return say("reply to a photo (a normal picture message) with !medspam")
                try:
                    r = requests.get(url, timeout=30)
                    r.raise_for_status()
                except Exception as e:
                    return say(f"could not download that photo: {str(e)[:80]}")
                data = r.content
            path = os.path.join(tempfile.gettempdir(), f"medspam_{self.owner_pk}_{tid}.jpg")
            remember(("medspam", tid), data=data)

            def loop(ev):
                last_log = 0.0
                try:
                    while not ev.is_set():
                        try:
                            if not os.path.exists(path):          # also after a pause / resume
                                with open(path, "wb") as f:
                                    f.write(data)
                            self._send_photo(tid, path)
                        except Exception as e:                    # never stops by itself: only -medspam / !stopall
                            if time.time() - last_log > 15:
                                last_log = time.time()
                                self.log(f"medspam send failed, still trying: {type(e).__name__}: {str(e)[:100]}", "⚠️")
                            ev.wait(config.RETRY_SECS)
                        ev.wait(self.delay(tid))          # same speed as !setdelay
                finally:
                    if self.tasks.get(("medspam", tid)) in (ev, None):
                        try:
                            os.remove(path)
                        except OSError:
                            pass
            self._start(("medspam", tid), loop, workers=1, tid=tid)
        elif cmd == "autobeef":
            if replay:
                target = replay["target"]
            elif m.reply:
                target = self._find_message(th, m.reply.id)
            else:
                target, _w = self._mention_target(tid, users, args)
                if target is None:
                    return say("reply to someone's message with !autobeef, or use !autobeef @username")
            if not beef.lines():
                return say("beef_lines.txt is missing")
            target = self._quotable(tid, target)
            tuid = str(getattr(target, "user_id", "") or "")
            remember(("autobeef", tid), target=target)
            tally = Tally()

            def loop(ev):
                while not ev.is_set():
                    seen = self.latest.get((tid, tuid)) or target
                    line = beef.pick(("b0", tid, tuid), getattr(seen, "text", "") or "")
                    self.send(tid, line, reply_to=target, cancelled=ev.is_set, tally=tally)
                    ev.wait(self.delay(tid))
            self._start(("autobeef", tid), loop, tid=tid)
            say("autobeef running. Stop with -autobeef or !stopall")
        elif cmd == "autobeef1":
            if not args:
                return say("usage: !autobeef1 @username")
            uid = self._uid_of(users, args[0])
            if not uid:
                return say("user not found in this chat")
            if not beef.lines():
                return say("beef_lines.txt is missing")
            # one reply per NEW message from that person (not a loop), mentioning them, a fresh line each time
            self.beef1[(tid, uid)] = True
            self.tallies[("autobeef1", tid, uid)] = Tally()
            say(f"autobeef1: replying to every new message from {args[0]}. Stop with -autobeef1 {args[0]} or !stopall")
        elif cmd == "autobeef3":
            if not args:
                return say("usage: !autobeef3 @username")
            uid = self._uid_of(users, args[0])
            if not uid:
                return say("user not found in this chat")
            if not beef.lines():
                return say("beef_lines.txt is missing")
            self.beef3[(tid, uid)] = True
            self.tallies[("autobeef3", tid, uid)] = Tally()
            say(f"autobeef3: replying to every new message from {args[0]} with big lines. Stop with -autobeef3 {args[0]} or !stopall")
        elif cmd == "chod":
            if not args:
                return say("usage: !chod @username")
            uid = self._uid_of(users, args[0])
            if not uid:
                return say("user not found in this chat")
            if not self.state["attacks"]:
                return say("no saved texts. Use /add attack <text> in Telegram")
            self.chod[(tid, uid)] = itertools.count()
            self.tallies[("chod", tid, uid)] = Tally()
            say(f"chod: replying to every new message from {args[0]} with your saved texts. Stop with -chod {args[0]} or !stopall")
        elif cmd == "chod1":
            if not self.state["attacks"]:
                return say("no saved texts. Use /add attack <text> in Telegram")
            self.chod1[tid] = itertools.count()
            say("chod1: replying to every new message in this chat with your saved texts. Stop with -chod1 or !stopall")
        elif cmd == "autobeef2":
            if not beef.lines():
                return say("beef_lines.txt is missing")
            self.beef2[tid] = True
            self.tallies[("autobeef2", tid)] = Tally()
            say("autobeef2: replying to every new message in this chat. Stop with -autobeef2 or !stopall")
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
                return say("usage: !react <emoji> (as a reply to the person's message, or !react <emoji> @username)")
            if m.reply:
                target = self._find_message(th, m.reply.id)
            else:
                target, _w = self._mention_target(tid, users, args)
                if target is None:
                    return say("reply to that person's message with !react <emoji>, or add @username")
            uid = str(getattr(target, "user_id", "") or getattr(m.reply, "user_id", "") or "")
            if not uid or uid == "None":
                return say("could not tell who that message is from")
            emo = next((w for w in args if not w.startswith('@')), args[0])
            self.react[(tid, uid)] = emo
            say(f"reacting {emo} to every new message from {users.get(uid, 'them')}. Stop with -react")
        elif cmd == "nclock":
            if not rest:
                return say("usage: !nclock <text>")
            if not th.is_group:
                return say("name lock works in group chats")
            if ("nc", tid) in self.tasks:            # a rename loop would fight the lock
                self.tasks.pop(("nc", tid)).set()
            self.nclocks[tid] = rest
            self._lock_seen[tid] = th.thread_title
            self._lock_poke(tid)
            say(f"name locked to: {rest}. Stop with -nclock")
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
                # A steady beat: one rename every NC_INTERVAL, each on its own thread and a free connection, so a
                # slow or failed request never lowers the rate. Only -nc / !stopall ends it.
                state = {"log": 0.0}

                def rename(cl, lk, title):
                    try:
                        if not ev.is_set():
                            cl.direct_thread_update_title(int(tid), title)
                    except Exception as e:
                        if not is_1404006(e):
                            self._restriction_alert(e)
                        if time.time() - state["log"] > 15:          # log at most every 15 s
                            state["log"] = time.time()
                            self.log(f"rename failed, still trying: {type(e).__name__}: {str(e)[:120]}", "⚠️")
                    finally:
                        lk.release()

                while not ev.is_set():
                    for cl, lk in self.senders:
                        if lk.acquire(blocking=False):
                            threading.Thread(target=rename, args=(cl, lk, f"{rest} {next(name_hearts)}"),
                                             daemon=True).start()
                            break
                    ev.wait(min(max(self.delay(tid), config.NC_INTERVAL), 0.5))   # always 2-3 per second
            remember(("nc", tid))
            self._start(("nc", tid), loop, workers=1, tid=tid)
            say("changing the group name in a loop. Stop with -nc or !stopall")
        elif cmd == "theme":
            if not th.is_group:
                return say("theme changer works in group chats")
            pick_lock = threading.Lock()
            last_theme = [None]

            def loop(ev):
                # Same behaviour as !nc: never stops on its own, a failure only costs a short pause.
                fails, last_log = 0, 0.0
                while not ev.is_set():
                    cl, lk = self._pick()
                    wait = min(max(self.delay(tid), THEME_MIN_DELAY), THEME_MAX_DELAY)
                    with lk:
                        if ev.is_set():
                            return
                        try:
                            with pick_lock:                  # random theme, never the same one twice in a row
                                theme_id = random.choice([t for t in THEME_IDS if t != last_theme[0]])
                                last_theme[0] = theme_id
                            self._theme(tid, theme_id, cl)
                            fails = 0
                        except ThemeUnsupported as e:        # 404 everywhere: keep trying, at the slow pace
                            self._theme_ep = None
                            if time.time() - last_log > 15:
                                last_log = time.time()
                                self.log(str(e), "⚠️")
                            wait = THEME_MAX_DELAY
                        except Exception as e:
                            fails += 1
                            if time.time() - last_log > 15:
                                last_log = time.time()
                                self.log(f"theme change failed ({fails} in a row), retrying: {type(e).__name__}: {str(e)[:400]}", "⚠️")
                    ev.wait(wait)
            remember(("theme", tid))
            self._start(("theme", tid), loop, tid=tid)
            say("changing the group theme in a loop. Stop with -theme or !stopall")
        elif cmd == "attack":
            if not args:
                return say("usage: !attack @username")
            uid = self._uid_of(users, args[0])
            if not uid:
                return say("user not found in this chat")
            if not self.state["attacks"]:
                return say("no attack texts saved. Use /add attack <text> in Telegram")

            if replay and replay["latest"] is not None:
                self.latest.setdefault((tid, uid), replay["latest"])
            remember(("attack", tid, uid), latest=self.latest.get((tid, uid)))
            counter = itertools.count()
            tally = Tally()
            handle = (users.get(uid) or args[0]).lstrip("@")

            def loop(ev):
                while not ev.is_set():
                    texts = self.state["attacks"]
                    if not texts:
                        ev.wait(1)
                        continue
                    tgt = self.latest.get((tid, uid))
                    if tgt:
                        self.send(tid, f"@{handle} {texts[next(counter) % len(texts)]}", reply_to=self._quotable(tid, tgt), cancelled=ev.is_set, tally=tally)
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
        elif len(parts) > 1 and kind in ("swipe1", "attack", "react", "autobeef1", "autobeef3", "chod"):
            uid = self._uid_of(users, parts[1])
            if not uid:
                return self.send(tid, "user not found in this chat", reply_to=reply, autodelete=0)
        n = self._fast_n.pop(str(m.id), None) if m is not None else None
        if n is None:
            n = self.stopchat(tid, kind, uid)
        self.send(tid, f"stopped {kind}" + (" for that person" if uid else "") if n else f"no {kind} running in this chat", reply_to=reply, autodelete=0)

    def set_delay(self, val):
        return self.state.set_delay(val)

    def set_admin(self, key, user, add):
        return self.state.set_admin(key, user, add)