# Publication metadata

## Common fields

| Field | Value |
|---|---|
| Title | Below Three-Halves for Half-Integral Weighted 2-Edge-Connected Spanning Subgraphs |
| Author | James Kurz |
| Affiliation | Independent Researcher |
| Email | james.kurz@gmail.com |
| ORCID | 0009-0005-1784-7675 |
| Date | 28 December 2026 |
| Version | 1.0.0 |
| DOI | 10.5281/zenodo.25736458 |
| Licence | Creative Commons Attribution 4.0 International (CC BY 4.0) |
| Language | English |
| Repository | https://github.com/jameskurz-personal/half-integral-2ecss |
| Funding | None |
| Competing interests | None |
| Peer review | None at the time of posting |

**MSC 2020.** Primary 90C27. Secondary 68W25, 05C40, 05C70, 90C05.

**Subject areas.** Data Structures and Algorithms (cs.DS); Combinatorics (math.CO); Optimization and Control (math.OC); Discrete Mathematics (cs.DM).

**Keywords.** approximation algorithms; 2-edge-connected spanning subgraph; half-integral solutions; cut relaxation; integrality gap; cubic graphs; network design; 4-regular graphs; fractional matroid colouring.

## Plain-English tagline

A network must survive the loss of any one link. When a feasible plan uses each link fully, halfway or not at all, we can build such a network for at most 126/85 times the plan's cost, in deterministic polynomial time for rational prices.

## Abstract (plain text)

We give a deterministic polynomial-time algorithm that rounds any feasible half-integral point of the cut relaxation for weighted 2-edge-connected spanning subgraphs within a factor of 126/85 ≈ 1.48235 for rational costs. Each input edge may be bought once. The bound improves on de Azevedo's 5/3 for general half-integral points and on the 3/2 of Fu, Klein and Koh for those without unit edges. We allow arbitrary degrees, including an odd number of half edges at a vertex.

For any nonnegative costs, a distribution keeps every unit edge and omits each half edge with probability exactly 22/85. The proof compares two adjacent edges for deletion in a cubic graph. When a cut obstructs one choice, we show that the other leaves room for an extra saving. Combined with the estimates of Hommelsheim and Kollenberg, the algorithm gives a factor of 630/337 for general points when positive costs vary by at most a factor of two.

We also improve Legault's uniform cover bound for 3-edge-connected cubic graphs from 7/9 to (117-3√57)/122. For half-integral subtour points built from four classes of pieces along nested four-edge cuts and unit paths, we obtain simple 2-vertex-connected spanning subgraphs within the sharp factor 4/3.

## Hexagon

| Field | Value |
|---|---|
| Type | Preprint, version 1 |
| Primary category | Theoretical computer science |
| Secondary category | Combinatorics |
| File | `paper/main.pdf` |
| Comments | 35 pages, 2 figures, 6 tables. Programs, certificates and Lean 4 formalization in the repository |
| Tool disclosure | AI systems (large language models) assisted in finding and drafting proofs, writing programs, literature search and editing. Finite claims were checked by deterministic programs in exact arithmetic. The full 126/85 < 3/2 rounding and exact-law theorems (alongside 3/2 and a pure-Mathlib SimpleGraph wrapper using SimpleGraph.Connected and SimpleGraph.IsBridge) are machine-checked in Lean v4.37.0 (lean/), with zero sorry, leanchecker exit 0, and standard axioms only ([propext, Classical.choice, Quot.sound]) |
| Related identifiers | doi:10.5281/zenodo.25736458 (archival record); hexagon:2612.10617v2 / doi:10.5281/zenodo.25736459 (companion paper on tours) |

## Zenodo

| Field | Value |
|---|---|
| Resource type | Publication / Preprint |
| DOI | 10.5281/zenodo.25736458 |
| Files | `paper/main.pdf`, `half-integral-2ecss-v1.0.0.zip` (source archive of the repository including paper, verifiers, certificates and Lean 4 formalization at tag `v1.0.0`) |
| Access | Open |
| Is supplemented by | https://github.com/jameskurz-personal/half-integral-2ecss |
| References | arXiv:2612.07810, arXiv:2612.04536, arXiv:2612.37593, arXiv:2612.37529, hexagon:2612.01610, arXiv:1706.01609, arXiv:1512.08070, doi:10.11606/D.45.2024.tde-22012025-113608 |

## ORCID

| Field | Value |
|---|---|
| Work type | Preprint |
| Title | as above |
| External identifiers | doi:10.5281/zenodo.25736458 (self), Hexagon number (self) |
| Role | Sole author |

## BibTeX

```bibtex
@misc{Kurz2026HalfIntegral2ECSS,
  author       = {James Kurz},
  title        = {Below Three-Halves for Half-Integral Weighted 2-Edge-Connected Spanning Subgraphs},
  year         = {2026},
  month        = dec,
  howpublished = {Preprint},
  note         = {Version 1.0.0},
  doi          = {10.5281/zenodo.25736458},
  url          = {https://github.com/jameskurz-personal/half-integral-2ecss}
}
```
