"""Hand constructions of Section 5: order two, doubled triangles, Theorem 5.2 for
points without unit edges, line graphs, the lower bound 4/3 and a bipartite atom."""
import random
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product

from graphs import min_cut_value, two_edge_connected, two_vertex_connected

THIRD, SIXTH = F(1, 3), F(1, 6)


def pairings(ports):
    a, b, c, d = ports
    return [({a, b}, {c, d}), ({a, c}, {b, d}), ({a, d}, {b, c})]


def crosses(d, marking):
    return all(len(d & block) == 1 for block in marking)


def check_marked_law(n, edges, marking, law):
    """Conditions (B1) to (B4) of Definition 5.3."""
    at = [[i for i, e in enumerate(edges) if v in e] for v in range(n)]
    load, single = defaultdict(F), defaultdict(F)
    assert sum(law.values()) == 1
    for omitted, p in law.items():
        assert p > 0 and two_edge_connected(n, edges, omitted)
        for i in omitted:
            load[i] += p
        for v in range(n):
            d = set(at[v]) & omitted
            assert len(d) == 1 or len(d) == 2 and crosses(d, marking[v])
            if len(d) == 1:
                single[v, min(d)] += p
    assert all(load[i] == THIRD for i in range(len(edges)))
    assert all(single[v, i] == SIXTH for v in range(n) for i in at[v])


def order_two():
    edges = [(0, 1)] * 4
    for m0, m1 in product(pairings(range(4)), repeat=2):
        third = next(p for p in pairings(range(4)) if p != m0 and p != m1)
        law = {frozenset([i]): SIXTH for i in range(4)}
        law.update({frozenset(b): SIXTH for b in third})
        check_marked_law(2, edges, [m0, m1], law)
    return 9


def doubled_triangle():
    edges = [(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)]
    at = [[i for i, e in enumerate(edges) if v in e] for v in range(3)]
    count = 0
    for marking in product(*(pairings(a) for a in at)):
        law = defaultdict(F)
        for v in range(3):
            options = [frozenset(d) for d in combinations(at[v], 2)
                       if edges[d[0]] != edges[d[1]] and crosses(set(d), marking[v])]
            for d in options:
                law[d] += THIRD / len(options)
        check_marked_law(3, edges, marking, law)
        count += 1
    return count


def no_unit_law(vertices, edges, skip):
    """Theorem 5.2: law on kept edges avoiding `skip`, every other edge kept 2/3."""
    names = [i for i in edges if i != skip]

    def pad(law):
        for i in names:
            over = sum(p for h, p in law.items() if i in h)
            assert over <= F(2, 3), (i, over)
            need = F(2, 3) - over
            for h in list(law):
                if need and i not in h:
                    q = min(need, law[h])
                    law[h] -= q
                    law[h | {i}] += q
                    need -= q
                    if not law[h]:
                        del law[h]
        return law

    def cut(s, es=edges):
        return [i for i, (u, v) in es.items() if (u in s) != (v in s)]

    vs = sorted(vertices)
    loops = {i: e for i, e in edges.items() if e[0] == e[1]}
    if loops:
        rest = {i: e for i, e in edges.items() if i not in loops}
        avoid = skip if skip in rest else min(rest)
        law = defaultdict(F, no_unit_law(vertices, rest, avoid))
        return pad(law)
    if len(vs) == 2:
        a, b, c = names[:3]
        return pad(defaultdict(F, {frozenset(p): THIRD for p in ((a, b), (b, c), (a, c))}))
    for k in range(2, len(vs) - 1):
        for s in combinations(vs, k):
            c = cut(set(s))
            if len(c) == 4 and skip in c:
                laws = []
                for shore in (set(s), set(vs) - set(s)):
                    cap = max(vs) + 1
                    small = {i: tuple(x if x in shore else cap for x in e)
                             for i, e in edges.items() if set(e) & shore}
                    laws.append(no_unit_law(shore | {cap}, small, skip))
                out, group = defaultdict(F), [defaultdict(list), defaultdict(list)]
                for g, law in zip(group, laws):
                    for h, p in law.items():
                        g[h & frozenset(c)].append((h, p))
                assert set(group[0]) == set(group[1]) and all(len(t) == 2 for t in group[0])
                for t in group[0]:
                    assert sum(p for _, p in group[0][t]) == THIRD
                    for (h, p), (g, q) in product(group[0][t], group[1][t]):
                        out[h | g] += p * q / THIRD
                return out
    ends = [v for v in edges[skip] if len(cut({v})) == 4]
    if not ends:
        rest = {i: e for i, e in edges.items() if i != skip}
        return pad(defaultdict(F, no_unit_law(vertices, rest, min(rest))))
    v = ends[0]
    other = {i: sum(edges[i]) - v for i in cut({v})}
    base = {i: e for i, e in edges.items() if v not in e}
    left = [u for u in vs if u != v]
    new = max(edges) + 1
    good = []
    for f in sorted(set(other) - {skip}):
        g, h = sorted(set(other) - {skip, f})
        split = dict(base)
        split[new], split[new + 1] = (other[skip], other[f]), (other[g], other[h])
        if all(len(cut(set(s), split)) >= 4 for k in range(1, len(left))
               for s in combinations(left, k)):
            good.append((f, split))
    assert len(good) >= 2, "admissible pairings"
    out = defaultdict(F)
    f, g = good[0][0], good[1][0]
    h = next(i for i in other if i not in (skip, f, g))
    for (partner, split), rest in zip(good[:2], ((g, h), (f, h))):
        for kept, p in no_unit_law(left, split, new).items():
            add = set(rest) if new + 1 in kept else {f, g}
            out[(kept - {new, new + 1}) | add] += p / 2
    return pad(out)


def random_4ec(r):
    while True:
        n = r.randrange(3, 8)
        edges = [tuple(r.sample(range(n), 2)) for _ in range(r.randrange(2 * n, 2 * n + 3))]
        if min_cut_value(n, edges, [1] * len(edges)) >= 4:
            return n, edges


def no_units(trials):
    r = random.Random(5)
    queue = [(5, list(combinations(range(5), 2)))] + [random_4ec(r) for _ in range(trials)]
    for n, edges in queue:
        law = no_unit_law(range(n), dict(enumerate(edges)), 0)
        assert sum(law.values()) == 1
        load = [F(0)] * len(edges)
        for h, p in law.items():
            assert two_edge_connected(n, edges, set(range(len(edges))) - h)
            for i in h:
                load[i] += p
        assert load == [F(0)] + [F(2, 3)] * (len(edges) - 1)
    return len(queue)


def line_graph(n, cubic):
    """Natural marking of L(J): one law outcome per matching and orientation."""
    edges, blocks = [], defaultdict(list)
    for v in range(n):
        for a, b in combinations([i for i, e in enumerate(cubic) if v in e], 2):
            blocks[a, v].append(len(edges))
            blocks[b, v].append(len(edges))
            edges.append((a, b, v))
    marking = [tuple(set(blocks[i, v]) for v in e) for i, e in enumerate(cubic)]
    matchings = [m for m in combinations(range(len(cubic)), n // 2)
                 if len({v for i in m for v in cubic[i]}) == n]
    law = defaultdict(F)
    for m in matchings:
        step = {}
        cycles = []
        left = set(range(n))
        while left:
            v = start = min(left)
            tour, last = [], None
            while True:
                i = next(i for i, e in enumerate(cubic) if v in e and i not in m and i != last)
                tour.append((v, i))
                left.discard(v)
                v, last = sum(cubic[i]) - v, i
                if v == start:
                    break
            cycles.append(tour)
        for flips in product((0, 1), repeat=len(cycles)):
            for tour, flip in zip(cycles, flips):
                for (v, i), (_, before) in zip(tour, tour[-1:] + tour[:-1]):
                    step[v] = before if flip else i
            omitted = frozenset(k for k, (a, b, v) in enumerate(edges) if step[v] not in (a, b))
            law[omitted] += F(1, len(matchings) * 2 ** len(cycles))
    check_marked_law(len(cubic), [e[:2] for e in edges], marking, law)
    return len(law)


def prism():
    """Prism with unit rungs, one unit of cost on each triangle edge: 4 against 3."""
    edges = [(0, 3), (1, 4), (2, 5), (0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]
    assert min_cut_value(6, edges, [2] * 3 + [1] * 6) == 4
    best = min(6 - len(d) for k in range(7) for d in combinations(range(3, 9), k)
               if two_edge_connected(6, edges, d))
    assert F(best, 3) == F(4, 3)


def bipartite_80():
    """Point-line graph of the symplectic quadrangle W(3): 80 vertices, girth eight."""
    points = [p for p in product(range(3), repeat=4) if next((x for x in p if x), 0) == 1]

    def norm(p):
        s = next(x for x in p if x)
        return tuple(x * s % 3 for x in p)
    lines = set()
    for x, y in combinations(points, 2):
        if (x[0] * y[1] - x[1] * y[0] + x[2] * y[3] - x[3] * y[2]) % 3 == 0:
            lines.add(frozenset([x, y, norm([a + b for a, b in zip(x, y)]),
                                 norm([a - b for a, b in zip(x, y)])]))
    lines = sorted(sorted(points.index(p) for p in l) for l in lines)
    assert len(points) == len(lines) == 40 and all(len(l) == 4 for l in lines)
    nb = [{40 + j for j, l in enumerate(lines) if v in l} for v in range(40)]
    nb += [set(l) for l in lines]
    assert all(len(a) == 4 for a in nb)
    # A^3 = 6A + J between the sides, so every other eigenvalue is at most sqrt(6)
    for x in range(40):
        for y in range(40, 80):
            assert sum(b in nb[a] for a in nb[x] for b in nb[y]) == 1 + 6 * (y in nb[x])
    # shores of 13..40 vertices: (4 - sqrt 6) s (1 - s/80) > 16, using sqrt 6 < 49/20
    assert F(49, 20) ** 2 > 6
    assert all((4 - F(49, 20)) * s * (1 - F(s, 80)) > 16 for s in range(13, 41))
    # girth eight: a shore of s <= 12 with a cycle spans at most s edges beyond a forest
    def girth_at_least_eight():
        for s in range(80):
            dist, par, queue = {s: 0}, {s: None}, [s]
            for v in queue:
                for u in nb[v]:
                    if u not in dist:
                        dist[u], par[u] = dist[v] + 1, v
                        queue.append(u)
                    elif u != par[v] and dist[u] + dist[v] + 1 < 8:
                        return False
        return True
    assert girth_at_least_eight()


if __name__ == "__main__":
    assert __debug__, "do not run with -O"
    print("order two, all markings:", order_two())
    print("doubled triangle, all markings:", doubled_triangle())
    print("points without unit edges, exact laws at load 2/3:", no_units(150))
    petersen = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
    petersen += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    k4, k33 = list(combinations(range(4), 2)), [(i, 3 + j) for i in range(3) for j in range(3)]
    print("line graphs of K4, K33, Petersen, outcomes:",
          line_graph(4, k4), line_graph(6, k33), line_graph(10, petersen))
    prism()
    print("prism lower bound: 4/3")
    bipartite_80()
    print("bipartite atom on 80 vertices: cyclic connectivity at least 16")
