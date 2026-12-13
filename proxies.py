"""Optional proxy pool.

If proxies.txt exists next to main.py (one proxy URL per line, # for comments) each hosted account is
given its own line, round-robin, and keeps it in creds.json. Both surfaces use it. Without the file
every account runs straight from the host IP, which is fine for a handful of accounts."""
import threading

import config

_LOCK = threading.Lock()
_lines = None
_next = 0


def _load():
    global _lines
    if _lines is None:
        try:
            with open(config.PROXY_FILE) as f:
                _lines = [x.strip() for x in f if x.strip() and not x.strip().startswith("#")]
        except Exception:
            _lines = []
    return _lines


def count():
    return len(_load())


def pick():
    """Next proxy in the list, or None when there is no list."""
    global _next
    lines = _load()
    if not lines:
        return None
    with _LOCK:
        p = lines[_next % len(lines)]
        _next += 1
    return p