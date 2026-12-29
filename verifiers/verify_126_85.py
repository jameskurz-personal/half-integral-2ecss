"""Exact algebra, full-input replays and targeted two-defect tests for Theorem 1."""

import gzip
import json
from collections import Counter
from fractions import Fraction as F
from random import Random
from pathlib import Path

import rounding as alg
from check_cubic_census import decode
from check_thm1 import random_point
from graphs import two_edge_connected


def algebra():
    q = F(22, 85)
    k = 1 / q - 1
    B = k - 3 + 1 / k
    assert (q, k, B) == (alg.q, alg.k, alg.bonus)
    assert k == F(63, 22) and B == F(295, 1386)
    rho = 2 * (1 - q)
    assert rho == F(126, 85) == F(3, 2) - F(3, 170)
    assert 1 / (3 * q) - 1 == (k - 2) / 3 == F(19, 66) > B
    assert q * (1 + B) == F(1681, 5355) < F(1, 3)
    t = (k - 1) / k
    assert t == F(41, 63) and k - 2 - t == (k - 1) * t - 1 == B
    assert k - 2 - 1 / (k - 1) == F(295, 902) > 0
    slack = k - 2 + B - 2 / (k - 1)
    assert slack == F(94, 28413) > 0
    assert slack * k * (k - 1) == 2 * k**3 - 7 * k**2 + 4 * k - 1
    assert slack * (k - 1) / k == F(94, 43659)
    assert q * (k - 2) == 1 - 3 * q == F(19, 85) > F(1, 5)
    r = q + F(1, 20)
    assert r == F(21, 68) < F(1, 3) and 1 - 2 * r == F(13, 34) > F(1, 5)
    assert 1 - F(1, 5) / 2 == F(9, 10) and F(80, 2**10) < F(1, 10)
    for M, goal in enumerate([F(378, 211), F(630, 337), F(882, 463), F(1134, 589)], 1):
        g = (2 - rho) / (1 + rho * M)
        assert 2 - g == rho * (1 + M * g) == 2 - F(44, 126 * M + 85) == goal
        assert goal < 2 - F(1, 5 * M + 3)
    assert 2 - F(1, 13) == F(25, 13)
    print("exact algebra passed (including endpoint slack and bounded costs)")


def full_inputs():
    path = Path(__file__).parent / "data" / "thm1_priced.jsonl.gz"
    with gzip.open(path, "rt") as src:
        rows = list(map(json.loads, src))
    assert len(rows) == 249
    rng = Random(20261228)
    fresh = [random_point(rng) for _ in range(120)]
    for z in fresh:
        z["prices"] = [str(F(rng.randrange(10**6), 11)) for _ in z["M"]]
    assert any(sum(v in e for e in z["M"]) % 2 for z in fresh for v in range(z["n"]))
    for z in rows + fresh:
        # Ignore the archived 1/4 answer. Check the new output against the input.
        inp = {key: z[key] for key in ("n", "U", "M", "prices")}
        omit = set(alg.optimize(inp)["omit"])
        edges = z["U"] + z["M"]
        w = dict(enumerate(map(F, z["prices"]), len(z["U"])))
        assert omit <= w.keys() and two_edge_connected(z["n"], edges, omit)
        assert 85 * sum(w[i] for i in omit) >= 22 * sum(w.values())
    print(f"new oracle on {len(rows)} archived and {len(fresh)} fresh inputs passed")


def blocked():
    # Graph6, free labels, baseline prices in increasing paid-label order.
    # Keep ties on the first pass, then perturb each price independently.
    fixtures = [
        ("EFz_", [2, 5, 8], [5, 2, 5, 4, 1, 6]),
        ("EFz_", [0, 1, 2], [6, 8, 4, 2, 7, 8]),
        ("G?zTb_", [0, 3, 10, 11], [9, 1, 3, 7, 4, 8, 2, 10]),
        ("G?zTb_", [0, 1, 10, 11], [7, 7, 2, 10, 6, 8, 2, 5]),
        ("G?zTb_", [1, 6, 8, 9], [4, 1, 2, 7, 1, 7, 9, 4]),
        ("G?zTb_", [1, 3, 6, 9], [6, 9, 3, 10, 2, 4, 10, 7]),
    ]
    rng = Random(12685)
    hits = Counter()
    alg.stats.clear()
    for code, free, prices in fixtures:
        n, edges = decode(code)
        E, U = dict(enumerate(edges)), set(free)
        labels = sorted(E.keys() - U)
        assert len(labels) == len(prices)
        assert len(set(range(n)) - set().union(*(E[i] for i in U))) == 2
        for trial in range(128):
            w = {
                i: F(1000 * p + (rng.randrange(-50, 51) if trial else 0), 97)
                for i, p in zip(labels, prices)
            }
            before = alg.stats.copy()
            D = alg.solve(E, U, w, F(22, 85), F(1, 10**6))
            changes = alg.stats - before
            # At this scale the positive tolerance is below the savings grid.
            assert D <= w.keys() and two_edge_connected(n, edges, D)
            assert 85 * sum(w[i] for i in D) >= 22 * sum(w.values())
            for cause in ("blocked at defect", "blocked by cut"):
                for move in ("first blocked", "second blocked"):
                    if changes[cause] and changes[move]:
                        assert changes["first blocked"] + changes["second blocked"] == 1
                        hits[cause, move] += 1
    assert len(hits) == 4 and min(hits.values()) >= 50
    for key in (
        "bonus small",
        "bonus large",
        "restored ports",
        "excluded",
        "table iterations",
    ):
        assert alg.stats[key] > 0
    print(
        "two-defect tests passed:",
        len(fixtures) * 128,
        "trials,",
        sum(hits.values()),
        "blocked",
    )
    assert alg.stats["deficit checks"] and alg.stats["potential checks"]
    print(
        "deficit and potential checks:",
        alg.stats["deficit checks"],
        alg.stats["potential checks"],
    )
    for key in sorted(hits):
        print("  ", *key, hits[key])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    algebra()
    full_inputs()
    blocked()
