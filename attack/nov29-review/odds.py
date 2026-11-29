"""Remaining odds after the public search's November 2026 coverage.

Reads the per-base expected counts of critique/results/reachability.json
(conditional random-digit model, unchanged) and the public coverage snapshot
saved in results/public-bases-2026-11-29.json. Prints, for each unsearched
base, the expected number of nice numbers left there, the cumulative
expectation, P(at least one) under a Poisson model, and the days the public
search would need at its late-November nice-only rate if its cost per
candidate stayed what it is now (pessimistic: edge filters prune slightly
more per candidate as the base grows).

Run from the repository root:  python3 attack/nov29-review/odds.py
"""
import json
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

model = json.load(open(os.path.join(ROOT, "critique/results/reachability.json")))
rows = {r["base"]: r for r in model["rows"]}

public = json.load(open(os.path.join(HERE, "results/public-bases-2026-11-29.json")))
coverage = {p["id"]: p["checked_niceonly"] / p["range_size"] for p in public}

rates = json.load(open(os.path.join(HERE, "results/public-search-rate-2026-11-29.json")))
daily = {}
for x in rates:
    if x["search_mode"] == "niceonly":
        daily[x["date"]] = daily.get(x["date"], 0.0) + x["total_range"]
full_days = sorted(daily)[:-1]  # the snapshot's last day is partial
recent = full_days[-5:]
rate = sum(daily[d] for d in recent) / len(recent)

searched = sum(rows[b]["expected_nice"] * coverage.get(b, 0.0) for b in rows if b != 10)
print(f"nice-only rate, mean of {recent[0]}..{recent[-1]}: {rate:.3g} candidates/day")
print(f"expected nice numbers in searched bases other than 10: {searched:.4f}")
print()
print(" base  covered  E_left   cum_E   P(>=1)  log10(days, cumulative)")
cum = 0.0
log_days = None
for b in sorted(rows):
    left = 1.0 - coverage.get(b, 0.0)
    if left <= 0:
        continue
    e = rows[b]["expected_nice"] * left
    cum += e
    # days = range * left / rate, accumulated in log space
    ld = rows[b]["log10_interval_count"] + math.log10(left) - math.log10(rate)
    log_days = ld if log_days is None else max(log_days, ld) + math.log10(1 + 10 ** (-abs(log_days - ld)))
    if b <= 80 or b in (90, 100, 110, 118, 122, 130):
        print(f"{b:5d}  {1 - left:7.3f}  {e:.5f}  {cum:.4f}  {1 - math.exp(-cum):.4f}  {log_days:6.2f}")
