"""Exact optima p*(G) for 4,872 cubic graphs, and 825 optima with a free perfect matching.

Primal: every law is recomputed with fractions.  Dual: a price vector w with
w(D) <= 1 - p* for every feasible omission D; the C++ program census_dual.cpp
enumerates the omissions by integer branch and bound.  Without a C++ compiler the
dual side is skipped and reported as skipped.
"""
import gzip
import json
import math
import shutil
import subprocess
import tempfile
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path

from graphs import edge_connectivity_at_least_three, two_edge_connected


def decode(code):
    n = ord(code[0]) - 63
    bits = "".join(format(ord(c) - 63, "06b") for c in code[1:])
    pairs = ((x, y) for y in range(n) for x in range(y))
    edges = [e for e, b in zip(pairs, bits) if b == "1"]
    assert Counter(v for e in edges for v in e) == Counter({v: 3 for v in range(n)})
    return n, edges


def primal(n, edges, r, free, seen):
    law = [(d, F(t)) for d, t in r["law"]]
    price = {i: F(t) for i, t in r["dual"]}
    q = 1 - F(r["p"])
    assert sum(price.values()) == 1 == sum(t for _, t in law)
    assert all(t > 0 and not free >> i & 1 for i, t in price.items())
    for d, t in law:
        assert t > 0
        if d not in seen:
            assert two_edge_connected(n, edges, {i for i in range(len(edges)) if d >> i & 1})
            seen.add(d)
    assert all(sum(t for d, t in law if d >> i & 1) >= q
               for i in range(len(edges)) if not free >> i & 1)
    scale = math.lcm(q.denominator, *(t.denominator for t in price.values()))
    assert scale < 1 << 55
    row = [n, len(edges), int(q * scale)]
    for i, (x, y) in enumerate(edges):
        row += [x, y, int(price.get(i, 0) * scale)]
    return " ".join(map(str, row)), len(law)


if __name__ == "__main__":
    assert __debug__, "do not run with -O"
    rows, terms, worst, count, matchings = [], 0, defaultdict(F), Counter(), []
    with gzip.open("data/cubic_census.jsonl.gz", "rt") as f:
        for line in f:
            r = json.loads(line)
            n, edges = decode(r["g"])
            kind = r["group"]
            three = edge_connectivity_at_least_three(n, edges)
            assert three == (kind != "two")
            seen = set()
            row, k = primal(n, edges, r, 0, seen)
            rows.append(row)
            terms += k
            key = (n, "3-edge-connected" if three else "two-edge cut")
            count[key] += 1
            worst[key] = max(worst[key], F(r["p"]))
            for free, s in r.get("free", []):
                row, k = primal(n, edges, s, free, seen)
                rows.append(row)
                terms += k
                matchings.append(F(s["p"]))
    for key in sorted(count):
        print(*key, count[key], "max", worst[key])
    assert max(p for (n, k), p in worst.items() if k[0] == "3") == F(11, 15)
    assert len(matchings) == 825 and max(matchings) == F(2, 3)
    print(f"primal laws: {len(rows)} with {terms} outcomes; free matchings: 825, max 2/3")
    compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if compiler is None:
        print("dual prices: SKIPPED, no C++ compiler found")
    else:
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp) / "dual"
            subprocess.run([compiler, "-std=c++17", "-O2", "census_dual.cpp", "-o", str(exe)], check=True)
            out = subprocess.run([str(exe)], input="\n".join(rows), text=True, capture_output=True, check=True)
        assert int(out.stdout.split()[-1]) == len(rows)
        print("dual prices verified:", len(rows))
