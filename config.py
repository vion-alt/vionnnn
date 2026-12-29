import os

# ---- Credentials: environment variables first, then local_secrets.py (never commit that file) ----
try:
    import local_secrets as _s
except ImportError:
    _s = None


def _secret(name, default=""):
    return os.getenv(name) or str(getattr(_s, name, default) or default)


OWNER_ID = int(_secret("OWNER_ID", "0"))
BOT_TOKEN = _secret("BOT_TOKEN")
# Log bot: a second bot that posts events/errors to the owner and to users with /access
LOG_BOT_TOKEN = _secret("LOG_BOT_TOKEN")
# Session bot: a third bot that sends each user their own saved Instagram session IDs (create it in BotFather)
SESSION_BOT_TOKEN = _secret("SESSION_BOT_TOKEN")
if not BOT_TOKEN or not OWNER_ID:
    raise SystemExit("Set BOT_TOKEN and OWNER_ID (environment variables, or in local_secrets.py).")

# Language of !tts voice notes (gTTS code: en, hi, es, ...)
TTS_LANG = os.getenv("TTS_LANG", "en")

# !song: longest song allowed (seconds) and an optional proxy for the download (YouTube often blocks server IPs)
SONG_MAX_SECONDS = int(os.getenv("SONG_MAX_SECONDS", "600"))
SONG_PROXY = os.getenv("SONG_PROXY", "").strip()
# Optional cookies.txt (Netscape format, exported from a logged-in browser): fixes YouTube "confirm you're not a bot"
SONG_COOKIES = os.getenv("SONG_COOKIES", os.path.join(os.path.dirname(os.path.abspath(__file__)), "cookies.txt"))

# !ai: free AIs first (Gemini, Groq, OpenRouter), paid Claude last; set at least one key (see ai.py)
GEMINI_API_KEY = _secret("GEMINI_API_KEY").strip()
GEMINI_MODEL = os.getenv("GEMINI_MODEL", "gemini-3.5-flash-lite")
GROQ_BUILTIN_KEY = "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"   # used if the GROQ_API_KEY env var is missing or rejected
GROQ_API_KEY = (os.getenv("GROQ_API_KEY") or GROQ_BUILTIN_KEY).strip()
GROQ_MODEL = os.getenv("GROQ_MODEL", "openai/gpt-oss-120b")
OPENROUTER_API_KEY = _secret("OPENROUTER_API_KEY").strip()
OPENROUTER_MODEL = os.getenv("OPENROUTER_MODEL", "meta-llama/llama-3.3-70b-instruct:free")
ANTHROPIC_API_KEY = _secret("ANTHROPIC_API_KEY").strip()
AI_MODEL = os.getenv("AI_MODEL", "claude-sonnet-5-5")        # the Claude model, used only if ANTHROPIC_API_KEY is set
AI_MAX_TOKENS = int(os.getenv("AI_MAX_TOKENS", "700"))
AI_TIMEOUT = 60

# ---- Behaviour ----
DEFAULT_DELAY = 0.05     # seconds between replies
MIN_DELAY = 0.0
WORKER_GAP = 0.015       # seconds between one worker's start and the next
ACCOUNT_GAP = 0.015      # seconds between hosted accounts when several run the same task / reply to the same message
CMD_POOL_MAX = int(os.getenv("CMD_POOL_MAX", "16"))   # most connections for commands sent at the same time (each command gets its own)
SEND_WORKERS = 10        # parallel senders for !swipe / !attack (higher = faster, riskier)

# ---- Warmup: the account watches reels and likes some, like a person using the app (helps against 'confirm you're human') ----
WARMUP = os.getenv("WARMUP", "1") != "0"                          # starts by itself for every hosted account; WARMUP=0 turns it off
WARMUP_CYCLE_SECS = int(os.getenv("WARMUP_CYCLE_SECS", "600"))    # one round every 10 minutes
WARMUP_REELS = int(os.getenv("WARMUP_REELS", "10"))               # reels watched per round
WARMUP_LIKES = int(os.getenv("WARMUP_LIKES", "5"))                # of those, how many are liked

# ---- !unfollow / /unfollow: slowly unfollow everyone an account follows ----
UNFOLLOW_PER_HOUR = int(os.getenv("UNFOLLOW_PER_HOUR", "250"))   # target speed (200-300 is the range asked for)
UNFOLLOW_LIMIT_PAUSE = 1800     # seconds to rest when Instagram limits the account, then it carries on

# ---- Polling and limits (no auto-sleep: the bot slows down instead of stopping) ----
# One inbox request per gap for the whole account, however many pollers run (see Engine._poll_wait).
# Hot = something is running or a message arrived in the last POLL_HOT_SECS. Faster than this gets DMs blocked.
POLL_GAP_HOT = float(os.getenv("POLL_GAP_HOT", "0.05"))     # seconds between inbox requests while active (5 per second)
POLL_GAP_IDLE = float(os.getenv("POLL_GAP_IDLE", "0.05"))   # seconds between inbox requests while quiet
POLL_HOT_SECS = 60
POLL_LANES = 1           # pollers per account; they only hide the request time, the gap above caps the rate
# Realtime (push) mode, see realtime.py: Instagram tells us about new DMs, so the inbox is only checked when pushed
# and once in a while as a safety net. Falls back to the polling above by itself if pushes do not arrive.
REALTIME = os.getenv("REALTIME", "1") != "0"
RT_GAP_IDLE = float(os.getenv("RT_GAP_IDLE", "8"))    # safety-net inbox check every N s while pushes are live (0 = none); it also notices a push connection that went silent
RT_GAP_HOT = float(os.getenv("RT_GAP_HOT", "2"))       # safety-net check while active
RT_MIN_GAP = float(os.getenv("RT_MIN_GAP", "0.05"))    # fastest reaction to a push (at most 4 inbox requests a second)
LIMIT_PAUSE = 1.0        # pause between inbox checks while Instagram is limiting (fixed, never grows)
RETRY_SECS = 0.5         # wait before trying a failed action again (always the same, never grows)
NC_INTERVAL = float(os.getenv("NC_INTERVAL", "0.35"))   # !nc: one rename every 0.35 s (about 3 per second)
NCLOCK_CHECK = 3.0       # !nclock: how often the real group name is looked up, in case no push announced a rename
NCLOCK_RETRY = 1.0       # !nclock: wait after a refused rename before the single retry
SEND_RETRIES = 4         # tries per message, spread over both surfaces, before giving up on that message

# ---- Sending over the realtime connection (fallback) ----
# When Instagram blocks the normal HTTP send (1404006), messages are sent through the realtime (MQTT) connection
# instead, the way the app itself does. MQTT_STICKY_SECS: keep using it that long before trying HTTP again.
MQTT_SEND = os.getenv("MQTT_SEND", "1") != "0"
MQTT_STICKY_SECS = float(os.getenv("MQTT_STICKY_SECS", "120"))

# ---- Surface failover ----
# Instagram meters the Android app surface and the web surface separately, so a DM block on one
# usually leaves the other working. On a block the bot switches surface instead of sleeping.
WEB_SURFACE = False     # never switch away from the main (app) connection
WEB_APP_ID = "936619743392459"
WEB_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
          "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36")
IOS_SURFACE = False      # third fallback: talk as the iPhone app when the web surface is blocked too
IOS_APP_ID = "124024574287414"
IOS_UA = ("Instagram 330.0.0.38.88 (iPhone15,2; iOS 17_5; en_US; en-US; scale=3.00; 1179x2556; 593426788) "
          "AppleWebKit/420+")
WEB_PROBE_SECS = 30      # try the app surface again this often while running on the web surface

# ---- Proxies (optional: leave proxies.txt absent to run from the host IP) ----
PROXY_FILE = os.getenv("PROXY_FILE", os.path.join(os.path.dirname(os.path.abspath(__file__)), "proxies.txt"))

# ---- Account creation (/create, !create) ----
SIGNUP_PASSWORD_LEN = 14     # length of a generated password
SIGNUP_CODE_TIMEOUT = 300    # seconds to wait for the email code before giving up
# Proxy used ONLY while creating an account (everything else keeps using the server IP). Residential/mobile works best.
SIGNUP_PROXY = os.getenv("SIGNUP_PROXY", "").strip()
SIGNUP_ATTEMPTS = 10         # how often the library re-asks for the code
SIGNUP_WAIT_SECONDS = 2      # pause between those re-asks

# Where state/session live. On visihost/Railway/Docker point this at a persistent volume.
DATA_DIR = os.getenv("DATA_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "data"))
os.makedirs(DATA_DIR, exist_ok=True)
STATE_FILE = os.path.join(DATA_DIR, "state.json")
ACCOUNTS_DIR = os.path.join(DATA_DIR, "accounts")
os.makedirs(ACCOUNTS_DIR, exist_ok=True)

# Shown to users whose timed access expired, so they know who to ask. Without it the bot looks the owner up itself.
OWNER_USERNAME = os.getenv("OWNER_USERNAME", "iclvion")