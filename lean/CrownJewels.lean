module

public import CrownJewels.Multigraph
public import CrownJewels.Wagner
public import CrownJewels.PortLaw
public import CrownJewels.OmissionLaw
public import CrownJewels.Cap
public import CrownJewels.Suppress
public import CrownJewels.ForbiddenDirection
public import CrownJewels.AtomTheorem
public import CrownJewels.Split
public import CrownJewels.HalfIntegral
public import CrownJewels.Exclusion
public import CrownJewels.Price
public import CrownJewels.Duality
public import CrownJewels.WeightedAtom
public import CrownJewels.BelowThreeHalves
public import CrownJewels.SimpleGraphBridge

/-!
# Four formalized results on half-integral TSP and 2-edge-connected subgraphs

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

1. `CrownJewels.Wagner`: no uniform cut-avoiding matching law on the Wagner graph.
2. `CrownJewels.PortLaw`: no symmetric port-law family closes under an odd doubled cycle at load
   `2/3`, and `U(0,0)` closes under every even one.
3. `CrownJewels.HalfIntegral`: every feasible half-integral point dominates, at `3/2`, a convex
   combination of simple spanning 2-edge-connected subgraphs.
4. `CrownJewels.BelowThreeHalves`: the same with factor `126/85 < 3/2`, through the weighted atom
   theorem at rate `22/85` (`CrownJewels.WeightedAtom`) and the exclusion lemma
   (`CrownJewels.Exclusion`). `CrownJewels.SimpleGraphBridge` restates it for Mathlib's
   `SimpleGraph`, with no definition of this library in the statement.
-/
