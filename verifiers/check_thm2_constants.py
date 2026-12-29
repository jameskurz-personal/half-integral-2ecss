"""Exact arithmetic of Section 4 and Appendix A: coefficients, thresholds, p_0."""
from fractions import Fraction as F
from itertools import product


def corner_check(r, z):
    c = 1 + r / 6
    k = max(c * (F(3, 2) - z), 1 + c * z)
    assert 0 < z <= F(1, 2) <= c * z <= 1
    # Appendix A.2, centers with one good pairing
    assert (1 + r / 3) - r / 6 == c
    assert F(1, 3) + (1 + r / 3) / 2 == c - F(1, 6)
    assert F(1, 2) + (1 + r / 3) / 2 == c
    assert c + (F(1, 2) - z) * c <= k
    # Appendix A.2, flexible centers: four corners and all sets of requesting arms
    for a, b in product((0, 1), repeat=2):
        lines = [(a, b), (1 - b, 1 - a), (a, 1 - b), (b, 1 - a)]
        for ask in product((0, 1), repeat=4):
            charge = sum(z * c * F(sum(l), 2) if q else F(max(l), 2) for l, q in zip(lines, ask))
            if (ask[0] and ask[1]) or (ask[2] and ask[3]):
                continue
            assert charge <= 1 + c * z <= k
    slack, total = 4 - r, 4 * (4 - r) - 2
    assert total > 0 and k * total < slack
    return r / (1 + r)


assert __debug__, "do not run with -O"
assert corner_check(F(99, 29), F(7, 16)) == F(99, 128)
assert corner_check(F(273, 80), F(433, 1004)) == F(273, 353)
assert 1 - F(273, 353) / F(99, 128) == F(1, 11649)
for r in (F(0), F(1), F(2)):            # an identity of degree two
    assert (4 - r) - (F(5, 4) + r / 8) * (14 - 4 * r) == (4 * r * r + 18 * r - 108) / 8
# r_0 = (sqrt(513) - 9)/4 lies strictly between 17/5 and 99/29 and in the range for z
assert (4 * F(17, 5) + 9) ** 2 < 513 < (4 * F(99, 29) + 9) ** 2
# p_0 = (sqrt 513 - 9)/(sqrt 513 - 5) = (117 - 3 sqrt 57)/122, using sqrt 513 = 3 sqrt 57:
# (3s - 9) * 122 = (117 - 3s)(3s - 5) with s^2 = 57, compared as a + b s
assert (-9 * 122, 3 * 122) == (-117 * 5 - 9 * 57, 117 * 3 + 15)
lo, hi = F(7549834435, 10 ** 9), F(7549834436, 10 ** 9)
assert lo ** 2 < 57 < hi ** 2
assert F(773364, 10 ** 6) < (117 - 3 * hi) / 122 < (117 - 3 * lo) / 122 < F(773365, 10 ** 6)
assert F(11, 15) < F(773364, 10 ** 6) < F(99, 128) < F(7, 9)
print("Theorem 2 constants: 99/128, 273/353, trial bound 11649 and p_0 = 0.773364... pass")

# The Wagner graph: every edge omitted with probability exactly 3/10
from graphs import two_edge_connected
E = [(0, 3), (0, 4), (1, 4), (0, 5), (1, 5), (2, 5), (1, 6), (2, 6), (3, 6), (2, 7), (3, 7), (4, 7)]
law = dict(zip((292, 517, 584, 786, 1122, 1164, 2193, 2312), (1, 1, 1, 1, 2, 1, 2, 1)))
assert sum(law.values()) == 10
for mask in law:
    assert two_edge_connected(8, E, {i for i in range(12) if mask >> i & 1})
assert all(sum(t for m, t in law.items() if m >> i & 1) == 3 for i in range(12))
print("Wagner graph: load exactly 7/10 on every edge")
