"""Marked rings C_m[2K_1], m >= 6: the law of Lemma 5.9 built from its description.

For every layer an admissible bijection i -> i+a_i pairs left ports with right
ports across the marking; h(i) = i+a_i.  The law depends on the four functions
h : {0,1} -> {0,1} only.  We build it for the requested layer functions and test
all conditions exactly.  Also checks the smallest nontrivial and cyclic cuts.
"""
import random
import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from multiprocessing import Pool

from graphs import two_edge_connected

HALF = F(1, 2)
FUNCTIONS = [(0, 1), (1, 0), (0, 0), (1, 1)]


def gap_law(s, h, g):
    """Law of (d, singles, e) in a gap of s single seams between doubles d and e.

    h, g are the functions of the first and last layer of the gap.  A single is
    (near end, far end)."""
    law = defaultdict(F)
    if s == 1:
        for i, j in product((0, 1), repeat=2):
            law[j ^ h[i], ((i, j),), i ^ g[j]] += F(1, 4)
    elif s == 2:
        for d, i, k in product((0, 1), repeat=3):
            j = d ^ h[i]
            law[d, ((i, j), (1 ^ j, k)), 1 ^ j ^ g[k]] += F(1, 8)
    else:
        for bits in product((0, 1), repeat=s + 1):
            d, e, i, k, *mid = bits
            far = [d ^ h[i], *mid, 1 ^ e ^ g[k], k]
            near = [i] + [1 ^ x for x in far[:-1]]
            law[d, tuple(zip(near, far)), e] += F(1, 2 ** (s + 1))
    return law


def patterns(m, constant):
    far_apart = [(i, j) for i, j in combinations(range(m), 2)
                 if constant[i] and constant[j] and j - i not in (1, m - 1)]
    if m % 2 == 0 and far_apart:
        return [(tuple(range(b, m, 2)), F(1, 3)) for b in (0, 1)] + [((), F(1, 3))]
    if m == 7:
        base = [(0, 2, 4), (1, 6), (3, 5)]
        for t in range(7):
            c = [constant[(i + t) % 7] for i in range(7)]
            if not c[5] and not c[0] or (c[1] or c[2]) and (c[3] or c[4]):
                return [(tuple(sorted((j + t) % 7 for j in p)), F(1, 3)) for p in base]
        raise AssertionError("pattern lemma fails")
    out = []
    for k, p in ((m // 3, F(3 - m % 3, 3)), (m // 3 + 1, F(m % 3, 3))):
        if p:
            out += [(tuple(sorted((t + 2 * j) % m for j in range(k))), p / m) for t in range(m)]
    return out


def ring_law(m, h):
    """Dictionary: omitted edges -> probability.  Edge 4j+2x+y joins (j,x), (j+1,y)."""
    constant = [f[0] == f[1] for f in h]
    law = defaultdict(F)
    for doubles, weight in patterns(m, constant):
        if not doubles:
            for near in product((0, 1), repeat=m):
                law[frozenset(4 * j + 2 * near[j] + (1 ^ near[(j + 1) % m])
                              for j in range(m))] += weight / 2 ** m
            continue
        gaps = []
        for a, b in zip(doubles, doubles[1:] + doubles[:1]):
            s = (b - a) % m - 1
            first, last = h[(a + 1) % m], h[b]
            moving = (first[0] != first[1]) + (last[0] != last[1])
            free = s >= 4 or s == 3 and moving >= 1 or s == 2 and moving == 2
            gaps.append((a, s, first, last, free, s == 1 and moving < 2))
        closing = [i for i, g in enumerate(gaps) if g[4]]
        split = [i for i, g in enumerate(gaps) if g[5]]
        assert closing or len(split) >= 2, "no closing gap"
        c = (closing or split)[0]
        gaps = gaps[c + 1:] + gaps[:c + 1]
        state = {(b, b, frozenset()): HALF for b in (0, 1)}
        for z, (a, s, first, last, *_) in enumerate(gaps):
            table, new = gap_law(s, first, last), defaultdict(F)
            for (start, d, omitted), p in state.items():
                rows = [(sg, e, q) for (d0, sg, e), q in table.items()
                        if d0 == d and (z < len(gaps) - 1 or e == start)]
                mass = sum(q for *_, q in rows)
                for sg, e, q in rows:
                    ids = {4 * a + d, 4 * a + 2 + (1 ^ d)}
                    ids |= {4 * ((a + t) % m) + 2 * x + y for t, (x, y) in enumerate(sg, 1)}
                    new[start, e, omitted | ids] += p * q / mass
            state = new
        for (_, _, omitted), p in state.items():
            law[omitted] += weight * p
    return law


def check(args):
    m, h = args
    n = 2 * m
    edges = [(2 * j + x, 2 * ((j + 1) % m) + y) for j in range(m) for x, y in product((0, 1), repeat=2)]
    at = [[i for i, e in enumerate(edges) if v in e] for v in range(n)]
    load, single, total = [F(0)] * len(edges), defaultdict(F), F(0)
    marks = []
    for j in range(m):
        for x in (0, 1):
            left = {i: 4 * ((j - 1) % m) + 2 * i + x for i in (0, 1)}
            right = {i: 4 * j + 2 * x + i for i in (0, 1)}
            marks.append((left, right, x, j))
    for omitted, p in ring_law(m, h).items():
        assert p > 0 and two_edge_connected(n, edges, omitted)
        total += p
        for i in omitted:
            load[i] += p
        for v in range(n):
            d = [i for i in at[v] if i in omitted]
            assert len(d) in (1, 2)
            if len(d) == 1:
                single[v, d[0]] += p
            else:
                left, right, x, j = marks[v]
                i = [i for i in (0, 1) if left[i] in d]
                k = [k for k in (0, 1) if right[k] in d]
                assert len(i) == len(k) == 1, "both omissions on one side"
                assert k[0] == i[0] ^ x ^ h[j][x], "omitted pair not of the admissible type"
    assert total == 1 and set(load) == {F(1, 3)}
    assert all(single[v, i] == F(1, 6) for v in range(n) for i in at[v])
    return 1


def ring_cuts(m):
    n = 2 * m
    edges = [(2 * j + x, 2 * ((j + 1) % m) + y) for j in range(m) for x, y in product((0, 1), repeat=2)]
    nb = [0] * n
    for u, v in edges:
        nb[u] |= 1 << v
        nb[v] |= 1 << u

    def cyclic(s):
        while s:
            low = [v for v in range(n) if s >> v & 1 and (nb[v] & s).bit_count() < 2]
            if not low:
                return True
            for v in low:
                s &= ~(1 << v)
        return False
    small, lam, full = 99, 99, (1 << n) - 1
    for s in range(1, 1 << (n - 1)):
        k = s.bit_count()
        if 2 <= k <= n - 2:
            c = sum((nb[v] & ~s).bit_count() for v in range(n) if s >> v & 1)
            small = min(small, c)
            if c < lam and cyclic(s) and cyclic(full ^ s):
                lam = c
    return m, small, lam


if __name__ == "__main__":
    assert __debug__, "do not run with -O"
    r = random.Random(20261228)
    jobs = [(6, h) for h in product(FUNCTIONS, repeat=6)]
    for m, k in ((7, 60), (8, 24), (9, 12), (10, 6)):
        jobs += [(m, tuple(r.choice(FUNCTIONS) for _ in range(m))) for _ in range(k)]
        jobs += [(m, (FUNCTIONS[0],) * m), (m, (FUNCTIONS[2],) * m)]
    with Pool(4) as pool:
        cuts = pool.map(ring_cuts, (6, 7))
        done = sum(pool.imap_unordered(check, jobs, chunksize=4))
    assert all(c == (m, 6, 8) for c, m in zip(cuts, (6, 7)))
    print("ring cuts: smallest nontrivial cut 6, smallest cut with cycles on both sides 8 (m = 6, 7)")
    print(f"ring laws: all {4 ** 6} layer types at m = 6 and {done - 4 ** 6} at m = 7..10 pass exactly")
