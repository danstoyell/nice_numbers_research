"""Check source hashes, graph, recorded replay and final axiom reports."""
import hashlib
import itertools
import json
import math
from collections import Counter
from pathlib import Path
import re

root = Path(__file__).resolve().parent

def verify(condition, explanation):
    if not condition:
        raise SystemExit(explanation)

def body(name):
    return (root/name).read_text(encoding="utf8")

def source(module):
    return module.replace(".", "/") + ".lean"

def graph(start):
    todo = [start]
    seen = set()
    while todo:
        name = todo.pop()
        if name in seen or not (root/source(name)).exists():
            continue
        seen.add(name)
        imports = re.findall(r"^import ([\w.]+)", body(source(name)), re.M)
        todo.extend(imports)
    return seen

def check_files():
    report = json.loads(body("sha256.json"))
    for name, digest in report.items():
        verify(hashlib.sha256((root/name).read_bytes()).hexdigest() == digest,
               f"File changed: {name}")
    seen = graph("Audit")
    verify(all(source(n) in report for n in seen), "Missing source in manifest")
    verify("NicenessConjectures.Checks" not in seen, "Unexpected upstream examples")
    verify("NicenessConjectures.Statements" in seen, "Missing problem statements")
    replay = body("replay.log")
    units = re.findall(r"^replayed (\S+) \(\d+\)$", replay, re.M)
    verify(set(units) == seen and len(units) == len(seen), "Replay graph mismatch")
    verify(body("modules.txt").splitlines() == units, "Unexpected replay order")
    total = sum(map(int, re.findall(r"^replayed \S+ \((\d+)\)$",replay,re.M)))
    verify(replay.splitlines()[-1].startswith(f"Replayed {len(units)} modules and {total} safe declarations over Mathlib."), "Incomplete replay")
    earlier=set()
    for unit in units:
        imports=set(re.findall(r"^import ([\w.]+)",body(source(unit)),re.M))
        verify((imports & seen) <= earlier, "Not dependency order: "+unit)
        verify(all(i == "Mathlib" or i.startswith("Mathlib.") for i in imports-seen), "Unaccounted source: "+unit)
        earlier.add(unit)
    official = {
        "Basic": "191f3f0e9760f297064e56442ce2fc1f1f578cc1",
        "Lemmas": "7cd2f147fc049a400166eae005f66e46c464d868",
        "Machine": "a25bae35e7b42c0769873fe509d9e49d5d08c8bc",
        "Statements": "5b928e046f51985c540bed57b3f63790b4bcdb6f",
    }
    for name, expected in official.items():
        raw=(root/"NicenessConjectures"/(name+".lean")).read_bytes()
        verify(hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()==expected,"Official source changed: "+name)
    log = body("verification.log")
    verify("sorryAx" not in log and "error:" not in log, "Error or placeholder in verification log")
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    verify(len(reports) >= 60, "Unexpectedly short axiom report")
    for name, raw in reports:
        deps = {a.strip() for a in raw.split(",") if a.strip()}
        verify(deps <= {"propext","Classical.choice","Quot.sound"}, f"Check axioms of {name}")
    for t in ("Niceness.conjecture_one", "last_two_labels", "last_two_labels_expanded"):
        verify(any(n==t for n, _ in reports), "Missing final axiom check: "+t)
    for target in ("of_coefficient","mixing_exponential","of_product_estimates","fixed_accuracy","from_three_estimates","reduction","local_tokens","finite_bounds"):
        verify(any(n == "Niceness.Audit.Joint."+target for n,_ in reports),
               f"Missing report for {target}")
    print(f"Checked {len(report)} file digests, {len(seen)} replayed modules and {len(reports)} axiom reports.")

def test_tokens():
    b = 8
    base = tuple(range(b))
    inventories = [base]
    for missing in itertools.combinations(base, 2):
        present = tuple(i for i in base if i not in missing)
        inventories.extend(present+pair for pair in itertools.combinations(present,2))
    count = 0
    for inv in inventories:
        nu = Counter(inv)
        D = math.prod(math.factorial(v) for v in nu.values())
        verify(D == (1 if inv == base else 4), "Inventory multiplicity")
        rows = Counter((inv[i],inv[j]) for i,j in itertools.permutations(base,2))
        for exterior in itertools.product(base, repeat=2):
            h = Counter(exterior)
            Z = math.prod(math.perm(nu[i],h[i]) for i in base)
            verify(Z == rows[exterior], "Exterior injection count")
            if not Z:
                continue
            remaining = nu - h
            residual = math.prod(math.factorial(v) for v in remaining.values())
            verify(Z * residual == D, "Residual multiplicity")
            count += 1
    orders = Counter(itertools.permutations(inventories[1]))
    verify(len(orders)==10080 and set(orders.values())=={4}, "Full permutation test")
    verify(len(inventories)==421 and count==13496, "Inventory or exterior total")
    print(f"Checked {len(inventories)} inventories and {count} feasible two-position exteriors in base 8.")

if __name__ == "__main__":
    check_files()
    test_tokens()
    print("Recorded final theorem: Niceness.conjecture_one : Niceness.conj1. Run Lean to recheck the proof.")
