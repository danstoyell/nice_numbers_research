"""Summarize bench_*.log and the client logs into the numbers quoted in REPORT.md.

usage: python3 summarize.py   (run in this folder after bench.sh; client logs are client_b*.txt)
"""
import re
import statistics
from pathlib import Path

HERE = Path(__file__).resolve().parent


def km_rates(path):
    rates, rows = [], []
    for line in path.read_text().splitlines():
        m = re.search(r"-> ([0-9.e+]+) numbers/s per thread", line)
        if m:
            rates.append(float(m.group(1)))
        m = re.match(r"keys (\d+): tops/key (\S+) bottoms/key (\S+) pairs/key (\S+) surv/key (\S+)", line)
        if m:
            rows.append(m.groups())
    return rates, rows


def client_rate(path):
    for line in path.read_text().splitlines():
        m = re.search(r"average over \d+ fields: ([0-9.e+]+) n/s", line)
        if m:
            return float(m.group(1))
    return None


for base in (62, 60, 58):
    rates, rows = km_rates(HERE / f"bench_{base}.log")
    cg = client_rate(HERE / f"client_b{base}.txt")
    cn = client_rate(HERE / f"client_b{base}_native.txt") if (HERE / f"client_b{base}_native.txt").exists() else None
    mean = statistics.mean(rates)
    line = f"base {base}: keymajor {mean:.3e} n/s (seeds: {', '.join(f'{r:.3e}' for r in rates)})"
    line += f"; client {cg:.3e}" + (f", native build {cn:.3e}" if cn else "")
    line += f"; speedup {mean / cg:.1f}x" + (f" ({mean / cn:.1f}x vs native)" if cn else "")
    print(line)
    for r in rows:
        print("   keys %s tops/key %s bottoms/key %s pairs/key %s surv/key %s" % r)
