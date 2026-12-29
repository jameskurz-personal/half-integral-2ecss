"""Sampler for Theorem 2: every edge of a 3-edge-connected cubic multigraph is kept
with probability exactly 99/128.  Standard library only.

At an atom of order at least ten, multiplicative weights propose a mixture of legal
deletions of one to three edges; the coordinatewise inequality of Lemma 4.1 is then
checked with fractions, so a sample is only drawn from a verified mixture.
"""
import random
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

from graphs import edge_connectivity_at_least_three, two_edge_connected

R = F(99, 29)
Q = 1 / (1 + R)                 # omission probability 29/128


def component(edges, omit, start):
    seen, queue = {start}, [start]
    while queue:
        x = queue.pop()
        for i, e in enumerate(edges):
            if i not in omit and x in e:
                y = e[0] + e[1] - x
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
    return seen


@lru_cache(None)
def essential_cut(n, edges):
    for c in combinations(range(len(edges)), 3):
        s = component(edges, c, 0)
        if 1 < len(s) < n - 1 and all((edges[i][0] in s) != (edges[i][1] in s) for i in c):
            return c, frozenset(s)
    return None


def suppress(n, edges, deleted):
    """Delete a matching and suppress its ends; each new edge carries its path."""
    ends = {v for i in deleted for v in edges[i]}
    paths = {(i,): e for i, e in enumerate(edges) if i not in deleted}
    for v in ends:
        (p, a), (q, b) = [(p, e) for p, e in paths.items() if v in e] + (
            [(p, e) for p, e in paths.items() if e == (v, v)])
        del paths[p], paths[q]
        paths[p + q] = (a[0] + a[1] - v, b[0] + b[1] - v)
    keep = {v: k for k, v in enumerate(v for v in range(n) if v not in ends)}
    items = sorted(paths.items())
    return len(keep), tuple((keep[a], keep[b]) for _, (a, b) in items), [p for p, _ in items]


def legal(n, edges, d):
    try:
        k, small, _ = suppress(n, edges, d)
    except ValueError:
        return False
    return all(a != b for a, b in small) and edge_connectivity_at_least_three(k, small)


def matchings(edges, size):
    for d in combinations(range(len(edges)), size):
        if len({v for i in d for v in edges[i]}) == 2 * size:
            yield d


@lru_cache(None)
def mixture(n, edges):
    """Deletions with probabilities, and the resulting omission probabilities."""
    m = len(edges)
    if n <= 8:                 # complete deletion sets, nothing is suppressed
        moves = [d for k in range(1, n // 2 + 1) for d in matchings(edges, k)
                 if two_edge_connected(n, edges, set(d))]
        gain = [{i: 1 for i in d} for d in moves]
    else:
        moves = [d for k in (1, 2, 3) for d in matchings(edges, k) if legal(n, edges, d)]
        gain = []
        for d in moves:
            ends = {v for i in d for v in edges[i]}
            g = {i: -float(1 / R) for i, e in enumerate(edges) if set(e) & ends}
            g.update({i: 1.0 for i in d})
            gain.append(g)
    weight, times = [1.0] * m, [0] * len(moves)
    for step in range(1, 40001):
        k = max(range(len(moves)), key=lambda k: sum(weight[i] * x for i, x in gain[k].items()))
        times[k] += 1
        for i, x in gain[k].items():
            weight[i] *= 1 - 0.05 * x
        if step % 100 == 0:
            omit = [F(0)] * m
            for t, d in zip(times, moves):
                if t:
                    ends = {v for i in d for v in edges[i]} if n > 8 else set()
                    for i, e in enumerate(edges):
                        omit[i] += F(t, step) * (1 if i in d else 0 if set(e) & ends else
                                                 Q if n > 8 else 0)
            if min(omit) >= Q:
                return [(d, t) for d, t in zip(moves, times) if t], omit
    raise AssertionError("no mixture found")


def coin(p, r):
    return r.randrange(p.denominator) < p.numerator


def sample(n, edges, r):
    """Set of kept edges; each edge is omitted with probability exactly Q."""
    m = len(edges)
    if n == 2:
        omitted, rate = {r.randrange(3)}, [F(1, 3)] * 3
    else:
        cut = essential_cut(n, edges)
        if cut:
            c, s = cut
            sides = []
            for shore in (s, frozenset(range(n)) - s):
                name = {v: k for k, v in enumerate(sorted(shore))}
                labels = [i for i, e in enumerate(edges) if set(e) & shore]
                sides.append((len(shore) + 1, tuple(tuple(name.get(v, len(shore)) for v in edges[i])
                                                    for i in labels), labels))
            small, large = sorted(sides, key=lambda t: t[0])
            kept = {large[2][i] for i in sample(large[0], large[1], r)}
            while True:
                more = {small[2][i] for i in sample(small[0], small[1], r)}
                if more & set(c) == kept & set(c):
                    return kept | more
        law, rate = mixture(n, edges)
        x = r.randrange(sum(t for _, t in law))
        for d, t in law:
            x -= t
            if x < 0:
                break
        omitted = set(d)
        if n > 8:
            k, small, paths = suppress(n, edges, d)
            used = sample(k, small, r)
            omitted |= {p[0] for i, p in enumerate(paths) if len(p) == 1 and i not in used}
    return {i for i in range(m) if i not in omitted or coin(1 - Q / rate[i], r)}


if __name__ == "__main__":
    assert __debug__, "do not run with -O"
    r = random.Random(1)
    petersen = tuple([(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
                     + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
    prism = tuple([(i, (i + 1) % 6) for i in range(6)] + [(i, i + 6) for i in range(6)]
                  + [(6 + i, 6 + (i + 1) % 6) for i in range(6)])

    def blow_up(n, edges, v):
        ports, out, k = {}, [], 0
        for i, e in enumerate(edges):
            e = list(e)
            if v in e:
                e[e.index(v)] = [v, n, n + 1][k]
                k += 1
            out.append(tuple(e))
        return n + 2, tuple(out + [(v, n), (n, n + 1), (v, n + 1)])
    nested = blow_up(*blow_up(*blow_up(10, petersen, 0), 0), 3)
    for name, n, edges in (("Petersen", 10, petersen), ("hexagonal prism", 12, prism),
                           ("Petersen with three nested triangles", *nested)):
        assert edge_connectivity_at_least_three(n, edges)
        trials, hits = 3000, [0] * len(edges)
        for _ in range(trials):
            kept = sample(n, edges, r)
            assert two_edge_connected(n, edges, set(range(len(edges))) - kept)
            for i in kept:
                hits[i] += 1
        dev = max(abs(h / trials - 99 / 128) for h in hits) / (99 * 29 / 128 ** 2 / trials) ** .5
        assert dev < 4.5
        print(f"{name}: {trials} samples, all 2-edge-connected, largest deviation {dev:.1f} standard errors")
