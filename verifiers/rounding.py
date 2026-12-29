"""Deterministic 126/85 rounding for feasible half-integral cut points.

Run python3 rounding.py input.json. Vertices are numbered 0 through n-1.
U and M are lists of unit and half edges. Optional prices on M are integers
or strings representing nonnegative rationals. Omitted labels index U + M.
Use solve only on cubic instances satisfying the invariants in Section 3.
"""

from fractions import Fraction as F
from itertools import combinations
from collections import Counter
import json
import sys

q = F(22, 85)
k = 1 / q - 1
bonus = k - 3 + 1 / k
stats = Counter()


def incidence(E, V=None):
    I = {v: set() for v in (V or ())}
    for e, (u, v) in E.items():
        assert u != v
        I.setdefault(u, set()).add(e)
        I.setdefault(v, set()).add(e)
    return I


def flood(E, I, v, D=()):
    A = {v}
    Q = [v]
    for v in Q:
        for e in I[v]:
            if e in D:
                continue
            for u in E[e]:
                if u not in A:
                    Q.append(u)
                    A.add(u)
    return A


def small(E, I):
    # Reduce label vectors modulo the span of incidence rows.
    B = {}
    J = list(E)
    ix = {e: i for i, e in enumerate(J)}
    for r in I.values():
        a = sum(1 << ix[e] for e in r)
        while a:
            j = a.bit_length() - 1
            if j not in B:
                B[j] = a
                break
            a ^= B[j]
    assert len(B) == len(I) - 1
    rem = {}
    rev = {}
    for i, e in enumerate(J):
        a = 1 << i
        if i in B:
            a = 0
            for j in range(i):
                if B[i] >> j & 1:
                    a ^= rem[J[j]]
        assert a, "bridge"
        if a in rev:
            yield frozenset((e, rev[a]))
            return
        rev[a] = e
        rem[e] = a
    stars = {frozenset(s) for s in I.values()}
    for a, b in combinations(sorted(E), 2):
        c = rev.get(rem[a] ^ rem[b])
        if c is not None and c > b and frozenset((a, b, c)) not in stars:
            yield frozenset((a, b, c))


def suppress(E, I, U, x, e):
    y = sum(E[e]) - x
    A, B = [sorted(I[i] - {e}) for i in (x, y)]
    H = {j: a for j, a in E.items() if j not in I[x] | I[y]}
    W = set(H) & U
    s = max(E) + 1
    t = s + 1
    for z, v, J in ((s, x, A), (t, y, B)):
        H[z] = tuple(sum(E[j]) - v for j in J)
        if set(J) <= U:
            W.add(z)
    return H, incidence(H), W, s, t, A, B


def reduce_support(z):
    n = z["n"]
    E = dict(enumerate(map(tuple, z["U"] + z["M"])))
    U = set(range(len(z["U"])))
    V = set(range(n))
    assert all(u in V and v in V and u != v for u, v in E.values())

    while len(V) > 1:
        I = incidence(E, V)
        C = next(small(E, I), None)
        if not C or len(C) != 2:
            break
        assert C <= U
        u, v = E[min(C)]
        V.remove(v)
        for e in list(E):
            if v in E[e]:
                w = sum(E[e]) - v
                if w == u:
                    del E[e]
                    assert e in U, "a two-cut can only contract unit edges"
                else:
                    E[e] = (w, u)
        stats["2-cut contraction"] += 1
    for v in sorted(V):
        I = incidence(E, V)
        if len(I[v]) <= 3:
            continue
        R = V - {v}
        groups = []
        while R:
            A = flood(E, I, min(R), I[v])
            R -= A
            g = sorted(e for e in I[v] if sum(E[e]) - v in A)
            assert len(g) >= 3
            groups.append(g)
        order = [g[i] for i in (0, 1) for g in groups] + [
            e for g in groups for e in g[2:]
        ]
        h = max(V) + 1
        V.remove(v)
        V.update(range(h, h + len(order)))
        j = max(max(E, default=-1) + 1, len(z["U"]) + len(z["M"]))
        for i, e in enumerate(order):
            E[e] = (h + i, sum(E[e]) - v)
            E[j + i] = (h + i, h + (i + 1) % len(order))
            U.add(j + i)
        stats["expansion"] += 1
    return E, U & set(E)


def total(w, D):
    return sum((w[i] for i in D), F(0))


def solve(E, U, w, r, eps, request=None):
    assert eps > 0 and set(E) - U == set(w) and all(x >= 0 for x in w.values())
    stats["calls"] += 1
    assert request is None or r == q and request in w
    goal = r * sum(w.values()) + (q * bonus * w[request] if request is not None else 0)
    if goal <= eps:
        return frozenset()
    out = active(E, U, w, r, eps, request)
    assert out <= w.keys() and total(w, out) >= goal - eps
    return out


def active(E, U, w, r, eps, request=None):
    I = incidence(E)
    V = set(I)
    C = next(small(E, I), None)
    if C:
        assert len(C) == 3
        L = flood(E, I, min(V), C)
        R = V - L
        if len(L) > len(R):
            L, R = R, L
        a = len(L) - 1
        b = len(R) - 1
        assert 2 <= a <= b

        def cap(X):
            return {
                j: tuple(v if v in X else max(V) + 1 for v in e)
                for j, e in E.items()
                if X.intersection(e)
            }

        S, T = cap(L), cap(R)
        assert request not in C
        if request is not None:
            stats["bonus small" if request in S else "bonus large"] += 1
        js = request if request in S else None
        jt = request if request in T else None
        ports = sorted(C - U)
        tr = [frozenset()] + [frozenset([i]) for i in ports]
        value = {t: F(0) for t in tr}
        ans = {t: t for t in tr}
        wi = {i: w[i] for i in S if i in w and i not in C}
        cnt = 0
        none = tr[0]
        prev_gap = None
        small_potential = F(0)
        while True:
            mean = value[none] + r * sum(value[t] - value[none] for t in tr[1:])
            gap = (
                r * sum(wi.values())
                + (q * bonus * wi[js] if js is not None else 0)
                - mean
            )
            if prev_gap is not None:
                assert gap <= F(9, 10) * prev_gap
                stats["deficit checks"] += 1
            prev_gap = gap
            if gap <= eps * a / (a + b):
                break
            ws = {**wi, **{i: value[none] - value[frozenset([i])] for i in ports}}
            small_potential += a**12 * sum(ws.values()) * 2 / gap
            d = solve(S, U & set(S), ws, r, gap / 2, js)
            cnt += 1
            t = d & C
            g = total(wi, d - C)
            assert g >= value[t] + gap / 2
            value[t] = g
            ans[t] = d
            if g > value[none]:
                value[none] = g
                ans[none] = d - C
        stats["table iterations"] += cnt
        stats["max iterations"] = max(stats["max iterations"], cnt)
        wh = {j: w[j] for j in T if j in w}
        for i in ports:
            wh[i] += value[frozenset([i])] - value[none]
        restore = {j for j in wh if wh[j] < 0}
        stats["restored ports"] += len(restore)
        for j in restore:
            wh[j] = F(0)
        large_eps = eps * b / (a + b)
        parent = (a + b) ** 12 * sum(w.values()) / eps
        assert small_potential + b**12 * sum(wh.values()) / large_eps <= parent - 1
        stats["potential checks"] += 1
        d = solve(T, U & set(T), wh, r, large_eps, jt) - restore
        return d | ans[d & C]
    Z = sorted(v for v in I if not I[v] & U)
    assert len(Z) <= 2 and (r == q or not Z) and (request is None or len(Z) <= 1)
    stats["atom " + str(len(Z))] += 1
    if len(V) <= 4:
        ds = [
            frozenset({j} | {i for i in E if set(E[j]).isdisjoint(E[i])}) - U
            for j in sorted(I[min(V)])
        ]
        return max(ds, key=lambda d: total(w, d))
    # With two defects choose the maximum safe incident price at either vertex.
    opts = []
    for x in Z:
        for e in sorted(I[x]):
            y = sum(E[e]) - x
            if y in Z:
                continue
            H, J, W, s, t, A, B = suppress(E, I, U, x, e)
            if any(
                not C & W and (set(Z) - {x}) & flood(H, J, H[t][0], C)
                for C in small(H, J)
            ):
                stats["excluded"] += 1
                continue
            opts.append((x, e))
        assert sum(a == x for a, i in opts) >= 2
    if not Z:
        e = max(sorted(w), key=w.get)
        x = E[e][0]
    else:
        x, e = max(opts, key=lambda a: w[a[1]])
    y = sum(E[e]) - x
    f = next(iter(I[y] - U - {e}), None)
    a = w[e]
    extra = set()
    tag = None
    force = False
    center = e
    u = x
    if f is not None and Z:
        v = sum(E[f]) - y
        # v may itself be the other defect.
        z = next(iter(set(Z) - {x}), None)
        blocked = v == z
        if z is not None and not blocked:
            H, J, W, s, t, A, B = suppress(E, I, U, y, f)
            blocked = any(
                not C & W and z in flood(H, J, H[t][0], C) for C in small(H, J)
            )
        if not blocked:
            if (k - 1) * w[f] - a >= (k - 2) * a - w[f]:
                center = f
                u = y
                force = True
                stats["second safe"] += 1
            else:
                stats["first safe"] += 1
        else:
            stats["blocked at defect" if v == z else "blocked by cut"] += 1
            b = min(w[i] for i in I[z])
            assert b <= a
            if v == z:
                b = min(w[i] for i in I[z] - {f})
            assert b <= a
            if (k - 1) * w[f] - a - b >= 0:
                if v != z:
                    extra = {min(sorted(I[z]), key=w.get)}
                center = f
                u = y
                force = True
                stats["second blocked"] += 1
            else:
                tag = z
                stats["first blocked"] += 1
    U0 = U | extra
    H, J, W, s, t, A, B = suppress(E, I, U0, u, center)
    wh = {i: w[i] for i in H if i in w and i not in U0}
    targets = {}
    for h, arms in ((s, A), (t, B)):
        if h in W:
            continue
        g = max(sorted(set(arms) - U0), key=w.get)
        if (force and h == s) or (tag is not None and h == t) or w[g] <= w[center]:
            W.add(h)
        else:
            wh[h] = w[g] - w[center]
            targets[h] = g
    keep = None
    if tag is not None:
        cuts = list(small(H, J))
        assert all(C & W for C in cuts)
        ports = set().union(*cuts)
        rem = (J[tag] - ports - {s, t}) & set(wh)
        # Remove every edge that meets a cap in the piece containing z.
        assert rem and max(wh[i] for i in rem) >= b
        keep = max(sorted(rem), key=wh.get)
    need = (
        (k - 2) * max(w.values())
        if not Z
        else (bonus * max(w[i] for i in I[x]) if len(Z) == 1 else 0)
    )
    assert w[center] + q * (
        sum(wh.values()) + (bonus * wh[keep] if keep is not None else 0)
    ) >= q * (sum(w.values()) + need)
    d = solve(H, W, wh, q, eps, keep)
    D = d - {s, t}
    for h in {s, t} & d:
        D = D | {targets[h]}
    if not d & {s, t}:
        D = D | {center}
    return D


def optimize(z):
    sys.setrecursionlimit(
        max(sys.getrecursionlimit(), 10 * (len(z["U"]) + len(z["M"])) + 200)
    )
    E, U = reduce_support(z)
    weights = [F(c) for c in z.get("prices", [1] * len(z["M"]))]
    assert len(weights) == len(z["M"]) and all(x >= 0 for x in weights)
    w = {i: weights[i - len(z["U"])] for i in set(E) - U}
    assert len(w) == len(weights)
    W = sum(w.values())
    d = F(1, 10 * max(2, len(w)))
    D = solve(E, U, w, q + d, d * W) if W else set()
    assert sum(weights[i - len(z["U"])] for i in D) >= q * sum(weights)
    return dict(
        n=z["n"], U=z["U"], M=z["M"], prices=list(map(str, weights)), omit=sorted(D)
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    with open(sys.argv[1], encoding="utf-8") as source:
        print(json.dumps(optimize(json.load(source, parse_float=F))))
