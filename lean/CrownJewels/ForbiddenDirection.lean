module

public import CrownJewels.Suppress

/-!
# At most one forbidden direction at an uncovered vertex

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

Let `x, z` be the only possible uncovered vertices of a cubic atom. The direction from `x` to its
neighbour `y₁` is forbidden when some all-paid 4-edge cut has `y₁, z` on one side and `x` and the
other two neighbours of `x` on the other. `not_both_forbidden` shows that two directions cannot both
be forbidden, by the two uncrossing identities
`d(T₁) + d(T₂) = d(A) + d(B) + 2 m(I, O) = d(I) + d(O) + 2 m(A, B)`.
-/

@[expose] public section

namespace CrownJewels

open Finset

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- A vertex all of whose edges are paid. -/
def Uncovered (G : Multigraph V E) (M : Finset E) (v : V) : Prop :=
  v ∈ G.verts ∧ G.cut G.edges {v} ⊆ M

/-- The number of edges between two vertex sets. -/
def between (G : Multigraph V E) (P Q : Finset V) : ℕ :=
  ∑ e ∈ G.edges, if (G.src e ∈ P ∧ G.tgt e ∈ Q) ∨ (G.src e ∈ Q ∧ G.tgt e ∈ P) then 1 else 0

/-- **Uncrossing identities.** For two shores with total boundary `d(T₁) + d(T₂)`. -/
theorem uncross (G : Multigraph V E) (T₁ T₂ : Finset V) :
    (G.cut G.edges T₁).card + (G.cut G.edges T₂).card =
      (G.cut G.edges (T₁ \ T₂)).card + (G.cut G.edges (T₂ \ T₁)).card +
        2 * G.between (T₁ ∩ T₂) (G.verts \ (T₁ ∪ T₂)) ∧
    (G.cut G.edges T₁).card + (G.cut G.edges T₂).card =
      (G.cut G.edges (T₁ ∩ T₂)).card + (G.cut G.edges (G.verts \ (T₁ ∪ T₂))).card +
        2 * G.between (T₁ \ T₂) (T₂ \ T₁) := by
  simp only [card_cut_eq_sum, between, mul_sum, ← sum_add_distrib]
  constructor <;> refine sum_congr rfl fun e he => ?_ <;>
  · have h1 := G.src_mem e he
    have h2 := G.tgt_mem e he
    simp only [Crosses, mem_inter, mem_sdiff, mem_union, h1, h2, true_and]
    by_cases a : G.src e ∈ T₁ <;> by_cases b : G.tgt e ∈ T₁ <;> by_cases c : G.src e ∈ T₂ <;>
      by_cases d : G.tgt e ∈ T₂ <;> simp [a, b, c, d]

/-- Cut of a disjoint union. -/
theorem cut_union (G : Multigraph V E) {P Q : Finset V} (h : Disjoint P Q) :
    (G.cut G.edges (P ∪ Q)).card + 2 * G.between P Q =
      (G.cut G.edges P).card + (G.cut G.edges Q).card := by
  simp only [card_cut_eq_sum, between, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have h1 : G.src e ∈ P → G.src e ∉ Q := fun h' => disjoint_left.1 h h'
  have h2 : G.tgt e ∈ P → G.tgt e ∉ Q := fun h' => disjoint_left.1 h h'
  simp only [Crosses, mem_union]
  by_cases a : G.src e ∈ P <;> by_cases b : G.tgt e ∈ P <;> by_cases c : G.src e ∈ Q <;>
    by_cases d : G.tgt e ∈ Q <;> simp [a, b, c, d] at h1 h2 ⊢

/-- The direction `x → y₁` is forbidden. -/
def Forbidden (G : Multigraph V E) (M : Finset E) (x z y₁ y₂ y₃ : V) : Prop :=
  ∃ T ⊆ G.verts, (G.cut G.edges T).card = 4 ∧ G.cut G.edges T ⊆ M ∧
    z ∈ T ∧ x ∉ T ∧ y₁ ∈ T ∧ y₂ ∉ T ∧ y₃ ∉ T

theorem Forbidden.swap {G : Multigraph V E} {M : Finset E} {x z y₁ y₂ y₃ : V}
    (h : G.Forbidden M x z y₁ y₂ y₃) : G.Forbidden M x z y₁ y₃ y₂ := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨T, h1, h2, h3, h4, h5, h6, h8, h7⟩

/-- A covered vertex has a neighbour through a free edge, on the same side of every all-paid cut. -/
theorem exists_free_nbr {G : Multigraph V E} (hl : G.Loopless) {M : Finset E} {y : V}
    (hy : y ∈ G.verts) (hc : ¬ G.Uncovered M y) :
    ∃ w ∈ G.verts, w ≠ y ∧ ¬ G.Uncovered M w ∧ ∀ T, G.cut G.edges T ⊆ M → (y ∈ T ↔ w ∈ T) := by
  have : ¬ G.cut G.edges {y} ⊆ M := fun h => hc ⟨hy, h⟩
  obtain ⟨f, hf, hfM⟩ := not_subset.1 this
  rw [mem_cut] at hf
  have hlf := hl f hf.1
  have hT : ∀ T, G.cut G.edges T ⊆ M → (G.src f ∈ T ↔ G.tgt f ∈ T) := fun T h => by
    by_contra hcon; exact hfM (h (mem_cut.2 ⟨hf.1, hcon⟩))
  have hu : ∀ w, (w = G.src f ∨ w = G.tgt f) → ¬ G.Uncovered M w := fun w hw h => by
    refine hfM (h.2 (mem_cut.2 ⟨hf.1, ?_⟩))
    simp only [Crosses, mem_singleton]
    rcases hw with rfl | rfl
    · simp [Ne.symm hlf]
    · simp [hlf]
  have h2 := hf.2
  simp only [Crosses, mem_singleton] at h2
  by_cases h3 : G.src f = y
  · refine ⟨G.tgt f, G.tgt_mem f hf.1, fun h => hlf (h3.trans h.symm), hu _ (Or.inr rfl),
      fun T h => ?_⟩
    rw [← h3]; exact hT T h
  · have h4 : G.tgt f = y := by tauto
    refine ⟨G.src f, G.src_mem f hf.1, h3, hu _ (Or.inl rfl), fun T h => ?_⟩
    rw [← h4]; exact (hT T h).symm

/-- **At most one forbidden direction.** -/
theorem not_both_forbidden {G : Multigraph V E} (hG : G.CubicAtom) {M : Finset E}
    {x z y₁ y₂ y₃ : V} {e₁ e₂ e₃ : E} (hx : G.Uncovered M x)
    (hcut : G.cut G.edges {x} = {e₁, e₂, e₃}) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (j1 : G.Joins e₁ x y₁) (j2 : G.Joins e₂ x y₂) (j3 : G.Joins e₃ x y₃)
    (c1 : ¬ G.Uncovered M y₁) (c2 : ¬ G.Uncovered M y₂) (c3 : ¬ G.Uncovered M y₃) :
    ¬ (G.Forbidden M x z y₁ y₂ y₃ ∧ G.Forbidden M x z y₂ y₁ y₃) := by
  rintro ⟨⟨T₁, s1, d1, p1, z1, x1, a1, b1, o1⟩, ⟨T₂, s2, d2, p2, z2, x2, b2, a2, o2⟩⟩
  have hem : ∀ f ∈ ({e₁, e₂, e₃} : Finset E), f ∈ G.edges := fun f hf =>
    (mem_cut.1 (hcut ▸ hf)).1
  have m1 := (j1.mem (hem _ (by simp))).2
  have m2 := (j2.mem (hem _ (by simp))).2
  have m3 := (j3.mem (hem _ (by simp))).2
  obtain ⟨u1, id1⟩ := G.uncross T₁ T₂
  rw [d1, d2] at u1 id1
  set A := T₁ \ T₂ with hA
  set B := T₂ \ T₁ with hB
  set I := T₁ ∩ T₂ with hI
  set O := G.verts \ (T₁ ∪ T₂) with hO
  have two : ∀ {S : Finset V} {u v : V}, u ∈ S → v ∈ S → u ≠ v → 2 ≤ S.card := fun hu hv hne =>
    one_lt_card.2 ⟨_, hu, _, hv, hne⟩
  -- each difference and the exterior contain a covered neighbour of `x` with its free neighbour
  obtain ⟨w1, n1, n1', -, q1⟩ := exists_free_nbr hG.loopless m1 c1
  obtain ⟨w2, n2, n2', -, q2⟩ := exists_free_nbr hG.loopless m2 c2
  obtain ⟨w3, n3, n3', cw3, q3⟩ := exists_free_nbr hG.loopless m3 c3
  have hw3x : w3 ≠ x := fun h => cw3 (h ▸ hx)
  have yA : y₁ ∈ A := by simp [hA, a1, a2]
  have wA : w1 ∈ A := by simp [hA, ← q1 _ p1, ← q1 _ p2, a1, a2]
  have yB : y₂ ∈ B := by simp [hB, b1, b2]
  have wB : w2 ∈ B := by simp [hB, ← q2 _ p1, ← q2 _ p2, b1, b2]
  have zI : z ∈ I := by simp [hI, z1, z2]
  have xO : x ∈ O := by simp [hO, hx.1, x1, x2]
  have yO : y₃ ∈ O := by simp [hO, m3, o1, o2]
  have wO : w3 ∈ O := by simp [hO, n3, ← q3 _ p1, ← q3 _ p2, o1, o2]
  have sA : A ⊆ G.verts := sdiff_subset.trans s1
  have sB : B ⊆ G.verts := sdiff_subset.trans s2
  have sI : I ⊆ G.verts := inter_subset_left.trans s1
  have sO : O ⊆ G.verts := sdiff_subset
  have hy3x : y₃ ≠ x := fun h => c3 (h ▸ hx)
  have dAI : Disjoint A I := disjoint_left.2 fun v h1 h2 => by simp [hA, hI] at h1 h2; tauto
  have dBI : Disjoint B I := disjoint_left.2 fun v h1 h2 => by simp [hB, hI] at h1 h2; tauto
  -- both sides of every corner used below have two vertices
  have ess : ∀ {S : Finset V}, S ⊆ G.verts → 2 ≤ S.card → (∃ u ∈ G.verts, ∃ v ∈ G.verts,
      u ≠ v ∧ u ∉ S ∧ v ∉ S) → 4 ≤ (G.cut G.edges S).card := by
    rintro S h1 h2 ⟨u, hu, v, hv, huv, hu', hv'⟩
    exact hG.four_le ⟨h1, h2, two (mem_sdiff.2 ⟨hu, hu'⟩) (mem_sdiff.2 ⟨hv, hv'⟩) huv⟩
  have xy : ∀ {S : Finset V}, S ⊆ T₁ ∪ T₂ → x ∉ S ∧ y₃ ∉ S := fun hS =>
    ⟨fun h => (mem_sdiff.1 xO).2 (hS h), fun h => (mem_sdiff.1 yO).2 (hS h)⟩
  have ess' : ∀ {S : Finset V}, S ⊆ T₁ ∪ T₂ → 2 ≤ S.card → 4 ≤ (G.cut G.edges S).card :=
    fun h1 h2 => ess (h1.trans (union_subset s1 s2)) h2
      ⟨x, hx.1, y₃, m3, hy3x.symm, (xy h1).1, (xy h1).2⟩
  have tA : A ⊆ T₁ ∪ T₂ := sdiff_subset.trans subset_union_left
  have tB : B ⊆ T₁ ∪ T₂ := sdiff_subset.trans subset_union_right
  have tI : I ⊆ T₁ ∪ T₂ := inter_subset_left.trans subset_union_left
  have eA := ess' tA (two yA wA n1'.symm)
  have eB := ess' tB (two yB wB n2'.symm)
  rcases Nat.lt_or_ge I.card 2 with hIc | hIc
  · -- `I = {z}`: two of its three edges go to the same difference
    have hI1 : I = {z} := by
      obtain ⟨v, hv⟩ := card_eq_one.1 (le_antisymm (by omega) (card_pos.2 ⟨z, zI⟩) : I.card = 1)
      rw [hv] at zI ⊢; rw [mem_singleton.1 zI]
    have cI : (G.cut G.edges I).card = 3 := by rw [hI1]; exact hG.cubic z (sI zI)
    have k1 := G.cut_union dAI
    have k2 := G.cut_union dBI
    have l1 := ess' (union_subset tA tI) (two (mem_union_left I yA) (mem_union_left I wA) n1'.symm)
    have l2 := ess' (union_subset tB tI) (two (mem_union_left I yB) (mem_union_left I wB) n2'.symm)
    have k3 : (G.cut G.edges I).card ≤ G.between A I + G.between B I + G.between I O := by
      simp only [card_cut_eq_sum, between, ← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      have h1 := G.src_mem e he
      have h2 := G.tgt_mem e he
      simp only [Crosses, hA, hB, hI, hO, mem_inter, mem_sdiff, mem_union, h1, h2, true_and]
      by_cases a : G.src e ∈ T₁ <;> by_cases b : G.tgt e ∈ T₁ <;> by_cases c : G.src e ∈ T₂ <;>
        by_cases d : G.tgt e ∈ T₂ <;> simp [a, b, c, d]
    omega
  · -- `d(O - x) = 3`
    have eI := ess' tI hIc
    have hsum : (G.cut G.edges (O.erase x)).card + (if x ∈ O then 2 else 0)
        = (G.cut G.edges O).card + 1 := by
      have hr : G.edges = (G.edges \ {e₁, e₂, e₃}) ∪ {e₁, e₂, e₃} :=
        (sdiff_union_of_subset hem).symm
      have key : ∀ S : Finset V, (G.cut G.edges S).card =
          (∑ f ∈ G.edges \ {e₁, e₂, e₃}, if G.Crosses S f then 1 else 0) +
          ((if ¬ (x ∈ S ↔ y₁ ∈ S) then 1 else 0) + ((if ¬ (x ∈ S ↔ y₂ ∈ S) then 1 else 0) +
            (if ¬ (x ∈ S ↔ y₃ ∈ S) then 1 else 0))) := by
        intro S
        rw [card_cut_eq_sum, ← sum_sdiff hem, sum_insert (by simp [h12, h13]),
          sum_insert (by simp [h23]), sum_singleton]
        simp only [j1.crosses, j2.crosses, j3.crosses]
      rw [key, key]
      have hrest : (∑ f ∈ G.edges \ {e₁, e₂, e₃}, if G.Crosses (O.erase x) f then 1 else 0)
          = ∑ f ∈ G.edges \ {e₁, e₂, e₃}, if G.Crosses O f then 1 else 0 := by
        refine sum_congr rfl fun f hf => ?_
        rw [mem_sdiff, ← hcut, mem_cut] at hf
        have h1 : ¬ G.Crosses {x} f := fun h => hf.2 ⟨hf.1, h⟩
        have h2 := hG.loopless f hf.1
        simp only [Crosses, mem_singleton, not_not] at h1
        have h3 : G.src f ≠ x := fun h => h2 (h.trans (h1.1 h).symm)
        have h4 : G.tgt f ≠ x := fun h => h2 ((h1.2 h).trans h.symm)
        simp only [Crosses, mem_erase, h3, h4, ne_eq, not_false_eq_true, true_and]
      have y1O : y₁ ∉ O := by simp [hO, a1]
      have y2O : y₂ ∉ O := by simp [hO, b2]
      rw [hrest]
      simp [xO, yO, y1O, y2O, hy3x]
    have eO : 4 ≤ (G.cut G.edges (O.erase x)).card :=
      ess ((erase_subset _ _).trans sO)
        (two (mem_erase.2 ⟨hy3x, yO⟩) (mem_erase.2 ⟨hw3x, wO⟩) n3'.symm)
        ⟨y₁, m1, w1, n1, n1'.symm,
          fun h => (mem_sdiff.1 (mem_of_mem_erase h)).2 (mem_union_left _ a1),
          fun h => (mem_sdiff.1 (mem_of_mem_erase h)).2 (tA wA)⟩
    simp only [xO, ite_true] at hsum
    omega

end Multigraph

end CrownJewels
