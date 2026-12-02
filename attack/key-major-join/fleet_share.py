"""Who does the public search, and on what hardware: GPU versus CPU share of the range checked.

usage: python3 fleet_share.py [start_date] [end_time]
  start_date  first day of the window (default 2026-11-01)
  end_time    end of the 24-hour window of full submissions (default 2026-12-02T11:00:00-05:00)

Reads the public PostgREST API at data.nicenumbers.net (no key needed):
  - cache_search_rate_daily: range checked per day, user and search mode;
  - submissions: each submission's `telemetry` (config.gpu, hardware.gpu_model, ...),
    with its field's range size.
Prints the window's totals by mode and user, each user's hardware in their most recent
nice-only submissions (sampled), and every nice-only submission of the last 24 hours.
"""
import collections
import json
import sys
import urllib.request
from datetime import datetime, timedelta

API = "https://data.nicenumbers.net"
START = sys.argv[1] if len(sys.argv) > 1 else "2026-11-01"
END = datetime.fromisoformat(sys.argv[2] if len(sys.argv) > 2 else "2026-12-02T11:00:00-05:00")
SEL = ("id,username,gpu:telemetry->config->>gpu,gpum:telemetry->hardware->>gpu_model,"
       "cpum:telemetry->hardware->>cpu_model,fields(range_size,base_id)")


def get(path):
    req = urllib.request.Request(API + path, headers={"User-Agent": "curl/8.5.0", "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=300) as r:
        return json.load(r)


def device(r):
    if r["gpu"] == "true":
        return "GPU: " + (r["gpum"] or "?")
    if r["gpu"] == "false":
        return "CPU: " + (r["cpum"] or "?")
    return "no telemetry"


def table(rows, title):
    tot = sum(r["fields"]["range_size"] for r in rows) or 1
    by, n = collections.defaultdict(float), collections.Counter()
    for r in rows:
        by[device(r)] += r["fields"]["range_size"]
        n[device(r)] += 1
    print(f"{title}: {len(rows)} submissions, {tot:.3e} numbers")
    for k, v in sorted(by.items(), key=lambda t: -t[1]):
        print(f"   {100 * v / tot:6.2f}%  {n[k]:5d}  {k}")


# 1. totals by mode and user over the window
daily = get(f"/cache_search_rate_daily?date=gte.{START}&date=lte.{END.date()}&order=date.asc")
mode, user = collections.defaultdict(float), collections.defaultdict(float)
for r in daily:
    mode[r["search_mode"]] += float(r["total_range"])
    if r["search_mode"] == "niceonly":
        user[r["username"]] += float(r["total_range"])
print(f"window {START} .. {END.date()}")
for k, v in mode.items():
    print(f"  {k}: {v:.3e} numbers")
tn = mode["niceonly"]
print("  niceonly by user:")
for k, v in sorted(user.items(), key=lambda t: -t[1]):
    print(f"   {100 * v / tn:6.2f}%  {k}")

# 2. each nice-only user's hardware, in their most recent submissions of the window
print()
for u in sorted(user, key=lambda k: -user[k]):
    lim = 3000 if user[u] / tn > 0.05 else 500
    rows = get(f"/submissions?select={SEL}&search_mode=eq.niceonly&username=eq.{u}"
               f"&submit_time=gte.{START}&submit_time=lt.{END.isoformat()}&order=id.desc&limit={lim}")
    table(rows, f"{u}, most recent nice-only (limit {lim})")

# 3. every nice-only submission of the last 24 hours of the window
print()
since = (END - timedelta(days=1)).isoformat()
rows, last = [], None
while True:
    q = (f"/submissions?select={SEL}&search_mode=eq.niceonly&submit_time=gte.{since}"
         f"&submit_time=lt.{END.isoformat()}&order=id.desc&limit=10000") + (f"&id=lt.{last}" if last else "")
    d = get(q.replace("+", "%2B"))
    rows += d
    if len(d) < 10000:
        break
    last = d[-1]["id"]
table(rows, f"all nice-only, {since} .. {END.isoformat()}")
bases = collections.Counter(r["fields"]["base_id"] for r in rows)
print("   bases:", dict(bases))
