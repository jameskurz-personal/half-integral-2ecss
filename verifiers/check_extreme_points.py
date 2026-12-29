"""Exact optima of the rounding problem at 31,623 half-integral points.

general  28,638 fractional extreme points of the cut relaxation on 4 to 10 vertices,
         after contraction of two-edge-connected blocks of unit edges;
sep10    2,985 half-integral subtour points on 3 to 10 vertices;

Each row has a law proving that the optimum is at most the stated value, and prices
proving that it is at least that value.  Upper bounds are checked for every row, lower
bounds by branch and bound on a sample.  The archive is a list: completeness of the
enumeration is not re-proved here.
"""
import gzip
import json
import random
from collections import Counter, defaultdict
from fractions import Fraction as F
from multiprocessing import Pool

from graphs import two_edge_connected


def cheapest(n, edges, price):
    """Minimum price of a two-edge-connected spanning subgraph, by omission search."""
    order = sorted((i for i in range(len(edges)) if price[i] > 0), key=lambda i: -price[i])
    free = sum(price)
    best = [F(0)]
    tail = [F(0)]
    for i in reversed(order):
        tail.append(tail[-1] + price[i])
    tail.reverse()

    def go(k, omit, saved):
        best[0] = max(best[0], saved)
        for j in range(k, len(order)):
            if saved + tail[j] <= best[0]:
                return
            d = omit | {order[j]}
            if two_edge_connected(n, edges, d):
                go(j + 1, d, saved + price[order[j]])
    go(0, frozenset(), F(0))
    return free - best[0]


def check(job):
    line, lower = job
    name, n, rows, value, prices, law = json.loads(line)
    edges, cap = [(u, v) for u, v, _ in rows], [w for *_, w in rows]
    value = F(value)
    load, total = [F(0)] * len(edges), F(0)
    for mask, p in law:
        p = F(p)
        assert p > 0
        total += p
        assert two_edge_connected(n, edges, {i for i in range(len(edges)) if not mask >> i & 1})
        for i in range(len(edges)):
            if mask >> i & 1:
                load[i] += p
    assert total == 1 and all(2 * l <= value * w for l, w in zip(load, cap))
    if lower:
        w = [F(0)] * len(edges)
        for i, p in prices:
            w[i] = F(p)
        assert sum(x * c for x, c in zip(w, cap)) == 2 and min(w) >= 0
        assert cheapest(n, edges, w) == value
    return name, n, value, lower


if __name__ == "__main__":
    assert __debug__, "do not run with -O"
    r = random.Random(3)
    with gzip.open("data/extreme_points.jsonl.gz", "rt") as f:
        jobs = [(line, r.random() < 0.1) for line in f]
    count, worst, lower = Counter(), defaultdict(F), 0
    with Pool(8) as pool:
        for name, n, value, low in pool.imap_unordered(check, jobs, chunksize=100):
            count[name] += 1
            worst[name] = max(worst[name], value)
            lower += low
    for name in sorted(count):
        print(name, count[name], "largest value", worst[name])
    assert max(worst.values()) == F(4, 3)
    print(f"upper bounds: {len(jobs)}; matching lower bounds checked: {lower}")
