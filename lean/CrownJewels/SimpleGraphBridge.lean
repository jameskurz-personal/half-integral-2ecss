module

public import CrownJewels.BelowThreeHalves
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The 126/85 rounding theorem for Mathlib's `SimpleGraph`

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

`half_integral_rounding_126_85` states the main theorem using only Mathlib notions: `SimpleGraph`,
`Connected`, `IsBridge`, `edgeFinset` and finite sums over `Sym2 V`. No definition of this library
occurs in the statement. The proof labels the edges of `G`, applies
`CrownJewels.half_integral_rounding_126_85`, and reads the chosen labels as a subgraph of `G`.
-/

public section

namespace CrownJewels.SimpleGraphBridge

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The labelled multigraph of `G`: vertices and unordered pairs are numbered, so that it lives in
`Type` whatever the universe of `V`. -/
private noncomputable def labelled (G : SimpleGraph V) [DecidableRel G.Adj] :
    Multigraph (Fin (Fintype.card V)) (Fin (Fintype.card (Sym2 V))) where
  verts := univ
  edges := G.edgeFinset.map (Fintype.equivFin (Sym2 V)).toEmbedding
  src i := Fintype.equivFin V ((Fintype.equivFin (Sym2 V)).symm i).out.1
  tgt i := Fintype.equivFin V ((Fintype.equivFin (Sym2 V)).symm i).out.2
  src_mem _ _ := mem_univ _
  tgt_mem _ _ := mem_univ _

omit [DecidableEq V] in
/-- The two ends of a label are the two ends of its edge. -/
private theorem ends (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card (Sym2 V))) :
    s((Fintype.equivFin V).symm ((labelled G).src i), (Fintype.equivFin V).symm ((labelled G).tgt i))
      = (Fintype.equivFin (Sym2 V)).symm i := by
  simp only [labelled, Equiv.symm_apply_apply]
  exact Quot.out_eq _

/-- A connected set of labels connects every graph that contains its edges. -/
private theorem reachable (G K : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset (Fin (Fintype.card (Sym2 V)))} (hF : (labelled G).ConnectedOn F)
    (hK : ∀ i ∈ F, (Fintype.equivFin (Sym2 V)).symm i ∈ K.edgeSet) (u v : V) :
    K.Reachable u v := by
  have h := hF (Fintype.equivFin V u) (mem_univ _) (Fintype.equivFin V v) (mem_univ _)
  have h' : Relation.ReflTransGen K.Adj ((Fintype.equivFin V).symm (Fintype.equivFin V u))
      ((Fintype.equivFin V).symm (Fintype.equivFin V v)) := by
    refine h.lift _ ?_
    rintro a b ⟨i, hi, hj⟩
    have h1 := hK i hi
    rw [← ends G i] at h1
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact SimpleGraph.Adj.symm h1
  rw [SimpleGraph.reachable_iff_reflTransGen]
  simpa only [Equiv.symm_apply_apply] using h'

/-- A label crosses `T` exactly when its edge has one end in `T` and one end outside. -/
private theorem crosses (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (Fin (Fintype.card V)))
    (i : Fin (Fintype.card (Sym2 V))) :
    (labelled G).Crosses T i ↔ ∃ u ∈ T.map (Fintype.equivFin V).symm.toEmbedding,
      ∃ v ∉ T.map (Fintype.equivFin V).symm.toEmbedding,
        (Fintype.equivFin (Sym2 V)).symm i = s(u, v) := by
  rw [← ends G i, Multigraph.Crosses]
  generalize (labelled G).src i = a
  generalize (labelled G).tgt i = b
  simp only [mem_map_equiv, Equiv.symm_symm]
  constructor
  · intro h
    by_cases ha : a ∈ T
    · exact ⟨_, by simpa using ha, _, by simpa using fun hb => h (iff_of_true ha hb), rfl⟩
    · exact ⟨_, by simpa using by_contra fun hb => h (iff_of_false ha hb), _,
        by simpa using ha, Sym2.eq_swap⟩
  · rintro ⟨u, hu, v, hv, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

/-- **Rounding half-integral points at `126/85 < 3/2`, for simple graphs.** Let `x` take values in
`{0, 1/2, 1}` on the edges of `G`, with total value at least `2` on every proper nonempty cut, and
let `c ≥ 0` be a cost. Then `G` has a connected bridgeless spanning subgraph `H` that contains every
edge with `x = 1`, uses only edges with `x ≠ 0`, and costs at most `126/85` times `c·x`. -/
theorem half_integral_rounding_126_85 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x c : Sym2 V → ℚ)
    (hx_val : ∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1)
    (hx_cut : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      (2 : ℚ) ≤ ∑ e ∈ G.edgeFinset with (∃ u ∈ S, ∃ v ∉ S, e = s(u, v)), x e)
    (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ H.Connected ∧ (∀ e, ¬ H.IsBridge e) ∧
      (∀ e ∈ G.edgeFinset, x e = 1 → e ∈ H.edgeSet) ∧
      (∀ e ∈ H.edgeSet, e ∈ G.edgeFinset ∧ x e ≠ 0) ∧
      ∑ e ∈ H.edgeFinset, c e ≤ (126 / 85 : ℚ) * ∑ e ∈ G.edgeFinset, c e * x e := by
  classical
  set ψ := Fintype.equivFin (Sym2 V) with hψ
  set φ := Fintype.equivFin V with hφ
  have hmem : ∀ i, i ∈ (labelled G).edges ↔ ψ.symm i ∈ G.edgeFinset := fun i => by
    simp [labelled, ← hψ, mem_map_equiv]
  have hpoint : HalfIntegralPoint (labelled G) (x ∘ ψ.symm) := by
    refine ⟨fun i hi => hx_val _ ((hmem i).1 hi), fun T _ hT hne => ?_⟩
    have hS := hx_cut (T.map φ.symm.toEmbedding) (hT.map) fun h => hne ?_
    · refine hS.trans_eq (sum_equiv ψ (fun e => ?_) fun e _ => by simp)
      rw [Multigraph.mem_cut, hmem, crosses, ψ.symm_apply_apply, mem_filter]
    · refine eq_univ_of_forall fun i => ?_
      have : φ.symm i ∈ T.map φ.symm.toEmbedding := h ▸ mem_univ _
      simpa [mem_map_equiv] using this
  have hloop : (labelled G).Loopless := fun i hi h => by
    have h1 := (hmem i).1 hi
    rw [hψ, ← ends G i, h, SimpleGraph.mem_edgeFinset] at h1
    exact G.loopless.irrefl _ h1
  obtain ⟨F, hFG, ⟨hconn, hdel⟩, hone, hsupp, hcost, hcost'⟩ :=
    CrownJewels.half_integral_rounding_126_85 (labelled G)
      (univ_nonempty_iff.2 ⟨φ (Classical.arbitrary V)⟩) hloop _ hpoint (c ∘ ψ.symm)
      fun i hi => hc _ ((hmem i).1 hi)
  have hE : (SimpleGraph.fromEdgeSet {e | ψ e ∈ F}).edgeSet = {e | ψ e ∈ F} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    intro e he
    have := (hmem _).1 (hFG he)
    rw [ψ.symm_apply_apply, SimpleGraph.mem_edgeFinset] at this
    exact G.not_isDiag_of_mem_edgeSet this
  have hEG : ∀ e, ψ e ∈ F → e ∈ G.edgeFinset := fun e he => by
    simpa using (hmem _).1 (hFG he)
  refine ⟨SimpleGraph.fromEdgeSet {e | ψ e ∈ F}, Classical.decRel _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← SimpleGraph.edgeSet_subset_edgeSet, hE]
    exact fun e he => SimpleGraph.mem_edgeFinset.1 (hEG e he)
  · exact ⟨reachable G _ hconn fun i hi => by rw [hE]; simpa [← hψ] using hi⟩
  · refine Sym2.ind fun u v => ?_
    rw [SimpleGraph.isBridge_iff, not_not]
    have hcon : (labelled G).ConnectedOn (F.erase (ψ s(u, v))) := by
      by_cases h : ψ s(u, v) ∈ F
      · exact hdel _ h
      · rwa [erase_eq_of_notMem h]
    refine reachable G _ hcon (fun i hi => ?_) u v
    rw [SimpleGraph.edgeSet_deleteEdges, hE]
    rw [mem_erase] at hi
    exact ⟨by simpa [← hψ] using hi.2, fun h => hi.1 (by simp [← Set.mem_singleton_iff.1 h, ← hψ])⟩
  · intro e he hxe
    rw [hE]
    exact hone _ ((hmem _).2 (by simpa using he)) (by simpa using hxe)
  · intro e he
    rw [hE] at he
    exact ⟨hEG e he, by simpa using hsupp _ he⟩
  · have h1 : ∑ e ∈ (SimpleGraph.fromEdgeSet {e | ψ e ∈ F}).edgeFinset, c e =
        ∑ i ∈ F, (c ∘ ψ.symm) i :=
      sum_equiv ψ (fun e => by rw [SimpleGraph.mem_edgeFinset, hE]; rfl) fun e _ => by simp
    have h2 : ∑ e ∈ G.edgeFinset, c e * x e =
        ∑ i ∈ (labelled G).edges, (c ∘ ψ.symm) i * (x ∘ ψ.symm) i :=
      sum_equiv ψ (fun e => by rw [hmem, ψ.symm_apply_apply]) fun e _ => by simp
    rw [h2]
    convert h1.trans_le (hcost.trans hcost')

/-- The classical factor `3/2`, as a corollary of `126/85 < 3/2`. -/
theorem half_integral_rounding_three_halves [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x c : Sym2 V → ℚ)
    (hx_val : ∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1)
    (hx_cut : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      (2 : ℚ) ≤ ∑ e ∈ G.edgeFinset with (∃ u ∈ S, ∃ v ∉ S, e = s(u, v)), x e)
    (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ H.Connected ∧ (∀ e, ¬ H.IsBridge e) ∧
      (∀ e ∈ G.edgeFinset, x e = 1 → e ∈ H.edgeSet) ∧
      (∀ e ∈ H.edgeSet, e ∈ G.edgeFinset ∧ x e ≠ 0) ∧
      ∑ e ∈ H.edgeFinset, c e ≤ (3 / 2 : ℚ) * ∑ e ∈ G.edgeFinset, c e * x e := by
  obtain ⟨H, i, h1, h2, h3, h4, h5, h6⟩ := half_integral_rounding_126_85 G x c hx_val hx_cut hc
  refine ⟨H, i, h1, h2, h3, h4, h5, h6.trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)⟩
  refine sum_nonneg fun e he => mul_nonneg (hc e he) ?_
  rcases hx_val e he with h | h | h <;> rw [h] <;> norm_num

end CrownJewels.SimpleGraphBridge
