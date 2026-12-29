"""Regression tests for the earlier 1/4 omission law and priced algorithm.

The tests use graphs.py only; the constructions under test are not trusted.
"""
import gzip
import json
import random
import sys
import time
from fractions import Fraction as F
from multiprocessing import Pool

from graphs import min_cut_value, two_edge_connected
from thm1_law import build
from thm1_oracle import optimize

Q = F(1, 4)


def edges_of(z):
    return [tuple(e) for e in z["U"] + z["M"]]


def check_law(z, law):
    """Exact marginals: units never omitted, halves omitted with probability 1/4."""
    edges, units = edges_of(z), len(z["U"])
    omitted = [F(0)] * len(edges)
    total = F(0)
    for p, d in law:
        p, d = F(p), set(d)
        assert p > 0 and d <= set(range(units, len(edges)))
        assert two_edge_connected(z["n"], edges, d)
        total += p
        for i in d:
            omitted[i] += p
    assert total == 1
    assert omitted == [F(0)] * units + [Q] * len(z["M"])
    return len(law)


def check_priced(z, out):
    edges, units = edges_of(z), len(z["U"])
    d, prices = set(out["omit"]), [F(p) for p in out["prices"]]
    assert d <= set(range(units, len(edges)))
    assert two_edge_connected(z["n"], edges, d)
    assert sum(prices[i - units] for i in d) >= Q * sum(prices)


def random_point(r):
    """A feasible half-integral point: random multigraph, then units where needed."""
    n = r.randrange(3, 9)
    edges = [(i, (i + 1) % n) for i in range(n)]
    for _ in range(r.randrange(n // 2, 2 * n)):
        u, v = r.sample(range(n), 2)
        edges.append((u, v))
    w = [1] * len(edges)
    shores = list(range(1, 1 << (n - 1)))
    r.shuffle(shores)
    for s in shores:
        cut = [i for i, (u, v) in enumerate(edges) if (s >> u ^ s >> v) & 1]
        while sum(w[i] for i in cut) < 4:
            i = r.choice([i for i in cut if w[i] == 1])
            w[i] = 2
    assert min_cut_value(n, edges, w) >= 4
    return {"n": n, "U": [e for e, x in zip(edges, w) if x == 2],
            "M": [e for e, x in zip(edges, w) if x == 1]}


def fresh(seed):
    r = random.Random(seed)
    z = random_point(r)
    k = len(z["M"])
    for p in ([1] * k, [r.randrange(10 ** 6) for _ in range(k)],
              [0 if r.random() < .6 else str(F(2 ** r.randrange(20), 13)) for _ in range(k)]):
        check_priced(z, optimize(dict(z, prices=p)))
    size = 0
    if k and len(z["U"]) + k <= 14:
        size = check_law(z, [(p, d) for d, p in build(z).items()])
    odd = any(sum(v in e for e in z["M"]) % 2 for v in range(z["n"]))
    return size, odd


if __name__ == "__main__":
    assert __debug__, "do not run with -O"
    start = time.time()
    with gzip.open("data/thm1_laws.jsonl.gz", "rt") as f:
        laws = [json.loads(x) for x in f]
    terms = sum(check_law(z, z["law"]) for z in laws)
    print(f"archived exact laws: {len(laws)} with {terms} outcomes")
    with gzip.open("data/thm1_priced.jsonl.gz", "rt") as f:
        priced = [json.loads(x) for x in f]
    for z in priced:
        check_priced(z, z)
        check_priced(z, optimize(z))
    print(f"priced roundings, archived and recomputed: {len(priced)}/{len(priced)}")
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    with Pool(4) as pool:
        out = pool.map(fresh, range(trials), chunksize=5)
    print(f"fresh random points: {trials}, with an odd half-degree: {sum(o for _, o in out)}, "
          f"full exact laws: {sum(s > 0 for s, _ in out)}")
    print(f"Quarter-rate regression checks passed in {time.time() - start:.0f} s")
