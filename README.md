# Below Three-Halves for Half-Integral Weighted 2-Edge-Connected Spanning Subgraphs

**For networks that must survive any one link failure, this paper lowers the worst-case cost of turning a fractional plan into a real network from 5/3 (1.667×) to 126/85 (1.482×) the plan’s cost.** That also beats the 3/2 (1.500×) guarantee for plans with no fully purchased links.

The plan can pay for all, half or none of each link. Across every division of the network into two groups, it must pay for at least two links in total. The algorithm keeps every fully paid link, decides which half-paid links to buy and buys each link at most once. It runs in deterministic polynomial time for rational prices.

The improvement also helps when a plan uses **other fractions**. If the most expensive link costs at most twice the cheapest, the cost guarantee improves from **1.923× to 1.869×** the minimum fractional cost. This application uses a result of [Hommelsheim and Kollenberg](https://arxiv.org/abs/2612.07810) for networks with at least three sites, positive rational prices and at most one link between each pair of sites.

[Read the paper](paper/main.pdf) · [Zenodo DOI 10.5281/zenodo.25736458](https://doi.org/10.5281/zenodo.25736458) · [Inspect the rounding algorithm](verifiers/rounding.py) · [Check the constants and hard cases](verifiers/verify_126_85.py) · [Browse the Lean 4 proof](lean/)

## What the proof saves

Write `U` for the fully paid edges and `M` for the half-paid edges. The fractional plan costs `c(U) + c(M)/2`. Theorem 1 bounds the final cost by **`c(U) + (63/85)c(M)`**. The premium falls entirely on the half-paid part. The proof also gives one distribution over valid networks in which each half-paid edge is omitted with probability exactly `22/85`. The algorithm finds one network meeting the cost bound without sampling from that distribution.

The proof reduces the problem to graphs with three edges at each vertex. At a difficult vertex it compares two adjacent edges for removal. A cut that blocks the second choice rules out the cuts that could spoil the first. This lets the algorithm count an extra saving in a smaller graph and follow just one branch.

## Results and limits

| Result | Guarantee | Scope |
|---|---|---|
| Theorem 1 | 126/85 ≈ 1.48235 | Any supplied half-integral cut solution and nonnegative costs, including unit edges and odd numbers of half edges at a vertex |
| Corollary 1.1 | 2 − 44/(126M + 85) | General cut solutions under the hypotheses above, with price ratio at most M ≥ 1. At M = 2 the bound is 630/337, down from 25/13 |
| Theorem 2 | (117 − 3√57)/122 ≈ 0.773365, with an expected polynomial-time sampler at 99/128 | Uniform edge inclusion in 3-edge-connected cubic multigraphs, improving Legault’s 7/9. The optimum across an essential three-edge cut is the larger optimum on its two capped sides |
| Theorem 3 | 4/3, with two-vertex connectivity | Half-integral subtour points on simple graphs built across nested four-edge cuts and unit paths from pieces of order ≤ 9, doubled triangles, marked rings of length ≥ 6 and bipartite atoms of cyclic edge-connectivity ≥ 16 |

Theorem 1 improves on [de Azevedo’s 5/3](https://doi.org/10.11606/D.45.2024.tde-22012025-113608) and on [Fu, Klein and Koh’s 3/2](https://arxiv.org/abs/2612.04536) in the half-integral case without unit edges. An optimal fractional plan can have other denominators, so the 1.482× guarantee requires a supplied half-integral plan. At equal prices the corollary gives 378/211, where Sebő and Vygen already give 4/3.

Section 5 also proves 4/3 for half-integral points without unit edges at arbitrary degrees. That result guarantees survival of an edge failure. The vertex-failure guarantee in Theorem 3 needs the extra structure of the subtour points.

## Replay the checks

From the repository root, use Python 3.10 or later. The Python programs use only the standard library. A C++17 compiler enables the cubic census dual check. The script reports a skip if no compiler is available.

```sh
./verify_all.sh
# Or select an interpreter explicitly
PYTHON=python3.12 ./verify_all.sh
# Run just the new exact checks
python3 verifiers/verify_126_85.py
```

The full script verifies [SHA256SUMS](SHA256SUMS) first. The new checks recompute the rational inequalities, round 249 archived and 120 fresh inputs and test 768 two-defect cases covering both blocked choices. The older `thm1_law.py` and `thm1_oracle.py` exercise the earlier 1/4 omission guarantee.

The proofs of Theorems 1 and 2 use no finite search. Theorem 3 uses exact certificates for 57,640 marked atoms on five through nine vertices. The replay checks both the laws and the enumeration. Appendix B explains the archive.

## Round a small network

The input lists vertices from zero, followed by the fully paid and half-paid edges. Optional prices refer to the half edges in order and default to one. Use integers or quoted fractions such as `"7/3"`.

```sh
cat > prism.json <<'JSON'
{"n":6,"U":[[0,3],[1,4],[2,5]],"M":[[0,1],[1,2],[0,2],[3,4],[4,5],[3,5]],"prices":[5,1,1,1,1,7]}
JSON
python3 verifiers/rounding.py prism.json
```

The output `"omit": [3, 8]` uses zero-based positions in the combined list `U + M`. It drops links 0–1 and 3–5, saving 12 of the 16 units of listed price. All three fully paid links stay in the network.

To rebuild the paper from the [LaTeX source](paper/main.tex), run `./paper/build.sh` with pdfLaTeX and BibTeX installed. Rebuilding changes the PDF checksum. Run the integrity check on the original files.

## Related Papers

| Paper | Question | DOI / Repository |
|---|---|---|
| *Half-Integral Points of the Subtour Polytope: Rounding, Nested Minimum Cuts, and the Four-Thirds Conjecture* | Tours from half-integral solutions (`hexagon:2612.10617v2`) | [10.5281/zenodo.25736459](https://doi.org/10.5281/zenodo.25736459) (concept [10.5281/zenodo.25729512](https://doi.org/10.5281/zenodo.25729512)) · [`half-integral-tsp`](https://github.com/jameskurz-personal/half-integral-tsp) |
| *Explicit Rounding for Metric TSP on Subtour Points with a Cut Gap* | Tours from solutions with other fractions | [10.5281/zenodo.25736461](https://doi.org/10.5281/zenodo.25736461) · [`gapped-subtour-rounding`](https://github.com/jameskurz-personal/gapped-subtour-rounding) |
| *Uniform Tour Covers of Cubic Graphs and Laminar Four-Edge Cuts* | How often a tour needs each edge before prices are known | [10.5281/zenodo.25736463](https://doi.org/10.5281/zenodo.25736463) · [`uniform-tour-covers`](https://github.com/jameskurz-personal/uniform-tour-covers) |

## About

**James Kurz**, Independent Researcher · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675) · [james.kurz@gmail.com](mailto:james.kurz@gmail.com)

AI systems assisted in developing and drafting the proofs, writing the programs, checking the arguments, searching the literature and editing the text. The author takes responsibility for the work. The paper has not undergone peer review.

The full 126/85 < 3/2 rounding and exact-law theorems (alongside the 3/2 theorem and a pure-Mathlib `SimpleGraph` wrapper using `SimpleGraph.Connected` and `SimpleGraph.IsBridge`) are machine-checked in Lean v4.37.0 (`lean/`), with zero `sorry`, `leanchecker` exit 0, and standard axioms only (`[propext, Classical.choice, Quot.sound]`). The Python replay checks the numerical identities and certificates.

The paper, software, Lean files and data are archived at [doi:10.5281/zenodo.25736458](https://doi.org/10.5281/zenodo.25736458) and licensed under [CC BY 4.0](LICENSE). See [CITATION.cff](CITATION.cff) and [publication metadata](METADATA.md).
