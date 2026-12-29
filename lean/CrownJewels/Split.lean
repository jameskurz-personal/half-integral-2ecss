module

public import CrownJewels.AtomTheorem

/-!
# Splitting vertices of degree at least four

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

`split G v e₁ e₂` moves the two edges `e₁, e₂` from `v` to a new vertex and joins the new vertex to
`v` by a new free edge. `exists_good_pair` finds a pair `e₁, e₂` for which the result is still
3-edge-connected. Repeating this until the graph is cubic replaces the expansion of `v` into a free
cycle. `threeEdgeConnected_law` is the resulting theorem for 3-edge-connected multigraphs of any
degrees in which every 3-edge cut contains a free edge.
-/

@[expose] public section

namespace CrownJewels

open Finset Multigraph

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Move `e₁, e₂` from `v` to a new vertex `none`, joined to `v` by a new edge `none`. -/
def split (G : Multigraph V E) (v : V) (hv : v ∈ G.verts) (e₁ e₂ : E) :
    Multigraph (Option V) (Option E) where
  verts := insertNone G.verts
  edges := insertNone G.edges
  src f := f.elim none fun f => if (f = e₁ ∨ f = e₂) ∧ G.src f = v then none else some (G.src f)
  tgt f := f.elim (some v) fun f =>
    if (f = e₁ ∨ f = e₂) ∧ G.tgt f = v then none else some (G.tgt f)
  src_mem f hf := by
    rcases f with - | f
    · simp
    · simp only [Option.elim]
      split_ifs
      · simp
      · simpa using G.src_mem f (by simpa using hf)
  tgt_mem f hf := by
    rcases f with - | f
    · simpa using hv
    · simp only [Option.elim]
      split_ifs
      · simp
      · simpa using G.tgt_mem f (by simpa using hf)

/-- The old vertices of a shore. -/
def old (S : Finset (Option V)) : Finset V := eraseNone S

variable {G : Multigraph V E} {v : V} {hv : v ∈ G.verts} {e₁ e₂ : E}

/-- A shore with the new vertex and `v` on the same side has the same cut as in `G`. -/
theorem split_cut_same {S : Finset (Option V)} (h : none ∈ S ↔ some v ∈ S) (F : Finset E) :
    (G.split v hv e₁ e₂).cut (insertNone F) S = (G.cut F (old S)).map Function.Embedding.some := by
  ext f
  rcases f with - | f
  · simp [Crosses, split, h]
  · simp only [mem_cut, some_mem_insertNone, mem_map, Function.Embedding.some_apply,
      Option.some.injEq, exists_eq_right, Crosses, split, Option.elim, old, mem_eraseNone]
    have k : ∀ w, ((if (f = e₁ ∨ f = e₂) ∧ w = v then none else some w) ∈ S ↔ some w ∈ S) := by
      intro w; split_ifs with h1
      · rw [h1.2, h]
      · rfl
    simp only [k]

theorem split_loopless (hl : G.Loopless) : (G.split v hv e₁ e₂).Loopless := by
  intro f hf
  rcases f with - | f
  · simp [split]
  · have := hl f (by simpa [split] using hf)
    simp only [split, Option.elim]
    split_ifs with h1 h2 h2
    · exact fun _ => this (h1.2.trans h2.2.symm)
    · simp
    · simp
    · simpa using this

/-- The edges not at `v` with exactly one end in `A`. -/
def inner (G : Multigraph V E) (v : V) (A : Finset V) : Finset E :=
  G.cut (G.edges \ G.cut G.edges {v}) A

/-- The edges between `v` and `A`. -/
def star (G : Multigraph V E) (v : V) (A : Finset V) : Finset E :=
  G.cut (G.cut G.edges {v}) A

theorem inner_add_star (v : V) (A : Finset V) :
    (G.cut G.edges A).card = (G.inner v A).card + (G.star v A).card := by
  rw [inner, star, card_cut_eq_sum, card_cut_eq_sum, card_cut_eq_sum]
  exact (sum_sdiff (filter_subset _ _)).symm

/-- **Choice of a pair to split.** At a vertex of degree at least two there are distinct edges
`e₁, e₂` at `v` such that no small cut of `G - v` traps both far ends: any set `A` that avoids `v`,
contains the far ends of both, misses some other vertex, and has at most one edge to the rest of
`G - v` has a cut of size at least four in `G`. -/
theorem exists_good_pair (h3 : G.ThreeEdgeConnected) (hv : v ∈ G.verts)
    (hd : 2 ≤ (G.cut G.edges {v}).card) :
    ∃ e₁ ∈ G.cut G.edges {v}, ∃ e₂ ∈ G.cut G.edges {v}, e₁ ≠ e₂ ∧
      ∀ A ⊆ G.verts.erase v, A ≠ G.verts.erase v → e₁ ∈ G.star v A → e₂ ∈ G.star v A →
        (G.inner v A).card ≤ 1 → 4 ≤ (G.cut G.edges A).card := by
  classical
  set W := G.verts.erase v with hW
  -- the sets with at most one edge to the rest of `G - v`
  let bad : Finset (Finset V) := W.powerset.filter fun A =>
    A.Nonempty ∧ A ≠ W ∧ (G.inner v A).card ≤ 1
  have hbad : ∀ A, A ∈ bad ↔ A ⊆ W ∧ A.Nonempty ∧ A ≠ W ∧ (G.inner v A).card ≤ 1 := by
    intro A; simp [bad]
  have hstar : ∀ A ∈ bad, 2 ≤ (G.star v A).card := by
    intro A hA
    rw [hbad] at hA
    have hvA : v ∉ A := fun h => by have := hA.1 h; simp [hW] at this
    have := h3 A (hA.1.trans (erase_subset _ _)) hA.2.1 fun h => hvA (h ▸ hv)
    rw [inner_add_star v] at this
    omega
  rcases bad.eq_empty_or_nonempty with h0 | hne
  · obtain ⟨e₁, h1, e₂, h2, h12⟩ := one_lt_card.1 (by omega : 1 < (G.cut G.edges {v}).card)
    refine ⟨e₁, h1, e₂, h2, h12, fun A hA hAW hs _ hi => ?_⟩
    have : A ∈ bad := (hbad A).2 ⟨hA, by
      rw [star, mem_cut, mem_cut] at hs
      by_contra hcon
      rw [not_nonempty_iff_eq_empty] at hcon
      subst hcon
      simp [Crosses] at hs, hAW, hi⟩
    simp [h0] at this
  obtain ⟨A₁, hA₁, hmin₁⟩ := exists_min_image bad card hne
  have hA₁' := (hbad A₁).1 hA₁
  have hcompl : W \ A₁ ∈ bad := by
    refine (hbad _).2 ⟨sdiff_subset, ?_, ?_, ?_⟩
    · rw [sdiff_nonempty]; exact fun h => hA₁'.2.2.1 (Subset.antisymm hA₁'.1 h)
    · intro h
      obtain ⟨u, hu⟩ := hA₁'.2.1
      have h2 := hA₁'.1 hu
      rw [← h] at h2
      exact (mem_sdiff.1 h2).2 hu
    · refine le_trans (card_le_card fun f hf => ?_) hA₁'.2.2.2
      rw [inner, mem_cut] at hf ⊢
      refine ⟨hf.1, fun h => hf.2 ?_⟩
      have hfe := (mem_sdiff.1 hf.1).1
      have hfv : ¬ G.Crosses {v} f := fun h' => (mem_sdiff.1 hf.1).2 (mem_cut.2 ⟨hfe, h'⟩)
      have k1 := G.src_mem f hfe
      have k2 := G.tgt_mem f hfe
      simp only [Crosses, mem_singleton, not_not] at hfv
      simp only [mem_sdiff, hW, mem_erase, k1, k2, and_true, ne_eq, hfv, h]
  have hbad2 : (bad.filter fun A => A ⊆ W \ A₁).Nonempty := ⟨_, mem_filter.2 ⟨hcompl, le_rfl⟩⟩
  obtain ⟨A₂, hA₂, hmin₂⟩ := exists_min_image _ card hbad2
  rw [mem_filter] at hA₂
  have hA₂' := (hbad A₂).1 hA₂.1
  have hdisj : Disjoint A₁ A₂ := disjoint_left.2 fun u h1 h2 => (mem_sdiff.1 (hA₂.2 h2)).2 h1
  obtain ⟨e₁, he₁⟩ := card_pos.1 (by have := hstar A₁ hA₁; omega : 0 < (G.star v A₁).card)
  obtain ⟨e₂, he₂⟩ := card_pos.1 (by have := hstar A₂ hA₂.1; omega : 0 < (G.star v A₂).card)
  -- the far end of a star edge
  have far : ∀ {f}, f ∈ G.cut G.edges {v} → ∃ u, u ≠ v ∧ ∀ A ⊆ W, (f ∈ G.star v A ↔ u ∈ A) := by
    intro f hf
    obtain ⟨u, hu, huv⟩ := exists_end hf
    refine ⟨u, huv, fun A hA => ?_⟩
    have hvA : v ∉ A := fun h => by have := hA h; simp [hW] at this
    rw [star, mem_cut, hu.crosses]
    simp [hf, hvA]
  have hs1 : e₁ ∈ G.cut G.edges {v} := (mem_cut.1 he₁).1
  have hs2 : e₂ ∈ G.cut G.edges {v} := (mem_cut.1 he₂).1
  have star_disj : ∀ {f}, f ∈ G.star v A₁ → f ∈ G.star v A₂ → False := by
    intro f h1 h2
    obtain ⟨u, -, hu⟩ := far (mem_cut.1 h1).1
    exact disjoint_left.1 hdisj ((hu _ hA₁'.1).1 h1) ((hu _ hA₂'.1).1 h2)
  refine ⟨e₁, hs1, e₂, hs2, fun h => star_disj he₁ (h ▸ he₂), fun A hA hAW h1 h2 hi => ?_⟩
  -- a minimal bad set that meets `A` lies inside `A`
  have absorb : ∀ B ∈ bad, (∀ C ∈ bad, C ⊆ B → B.card ≤ C.card) → (∃ u ∈ B, u ∈ A) → B ⊆ A := by
    rintro B hB hmin ⟨u, huB, huA⟩
    by_contra hBA
    have hB' := (hbad B).1 hB
    have p1 : 2 ≤ (G.inner v (B ∩ A)).card := by
      by_contra hcon
      have hC : B ∩ A ∈ bad := (hbad _).2 ⟨inter_subset_left.trans hB'.1,
        ⟨u, mem_inter.2 ⟨huB, huA⟩⟩, fun h => hBA fun w hw =>
          (mem_inter.1 (h ▸ hB'.1 hw : w ∈ B ∩ A)).2, by omega⟩
      have hlt : (B ∩ A).card < B.card := card_lt_card
        ⟨inter_subset_left, fun h => hBA fun w hw => (mem_inter.1 (h hw)).2⟩
      have := hmin _ hC inter_subset_left
      omega
    have p2 : 2 ≤ (G.inner v (B \ A)).card := by
      by_contra hcon
      have hC : B \ A ∈ bad := (hbad _).2 ⟨sdiff_subset.trans hB'.1, sdiff_nonempty.2 hBA,
        fun h => (mem_sdiff.1 (h ▸ hB'.1 huB : u ∈ B \ A)).2 huA, by omega⟩
      have hlt : (B \ A).card < B.card := card_lt_card
        ⟨sdiff_subset, fun h => (mem_sdiff.1 (h huB)).2 huA⟩
      have := hmin _ hC sdiff_subset
      omega
    have p3 : (G.inner v (B ∩ A)).card + (G.inner v (B \ A)).card ≤
        (G.inner v B).card + 2 * (G.inner v A).card := by
      simp only [inner, card_cut_eq_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun f _ => ?_
      simp only [Crosses, mem_inter, mem_sdiff]
      by_cases a : G.src f ∈ B <;> by_cases b : G.tgt f ∈ B <;> by_cases c : G.src f ∈ A <;>
        by_cases d : G.tgt f ∈ A <;> simp [a, b, c, d]
    have := hB'.2.2.2
    omega
  have q1 : A₁ ⊆ A := by
    obtain ⟨u, -, hu⟩ := far hs1
    exact absorb A₁ hA₁ (fun C hC _ => hmin₁ C hC) ⟨u, (hu _ hA₁'.1).1 he₁, (hu _ hA).1 h1⟩
  have q2 : A₂ ⊆ A := by
    obtain ⟨u, -, hu⟩ := far hs2
    exact absorb A₂ hA₂.1 (fun C hC hCA => hmin₂ C (mem_filter.2 ⟨hC, hCA.trans hA₂.2⟩))
      ⟨u, (hu _ hA₂'.1).1 he₂, (hu _ hA).1 h2⟩
  have hun : G.star v A₁ ∪ G.star v A₂ ⊆ G.star v A := by
    intro f hf
    rcases mem_union.1 hf with hf | hf <;> obtain ⟨u, -, hu⟩ := far (mem_cut.1 hf).1
    · exact (hu _ hA).2 (q1 ((hu _ hA₁'.1).1 hf))
    · exact (hu _ hA).2 (q2 ((hu _ hA₂'.1).1 hf))
  have := card_le_card hun
  rw [card_union_of_disjoint (disjoint_left.2 fun f => star_disj)] at this
  have := hstar A₁ hA₁
  have := hstar A₂ hA₂.1
  rw [inner_add_star v]
  omega

/-- The cut of the split graph at a shore that contains the new vertex but not `v`. Here `A` is the
set of old vertices of the shore. -/
theorem split_cut_sep (h1 : e₁ ∈ G.cut G.edges {v}) (h2 : e₂ ∈ G.cut G.edges {v}) (h12 : e₁ ≠ e₂)
    {S : Finset (Option V)} (hn : none ∈ S) (hvS : some v ∉ S) :
    ((G.split v hv e₁ e₂).cut (G.split v hv e₁ e₂).edges S).card +
        2 * ((if e₁ ∈ G.star v (old S) then 1 else 0) + (if e₂ ∈ G.star v (old S) then 1 else 0)) =
      1 + (G.cut G.edges (old S)).card + 2 := by
  have hsub : ({e₁, e₂} : Finset E) ⊆ G.edges := by
    intro f hf; simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl
    exacts [(mem_cut.1 h1).1, (mem_cut.1 h2).1]
  have hold : ∀ w, w ∈ old S ↔ some w ∈ S := fun w => by simp [old]
  have hvold : v ∉ old S := by rw [hold]; exact hvS
  rw [card_cut_eq_sum, card_cut_eq_sum]
  change (∑ f ∈ insertNone G.edges, _) + _ = _
  rw [sum_insertNone]
  have hnone : (if (G.split v hv e₁ e₂).Crosses S none then 1 else 0) = 1 := by
    simp [Crosses, split, hn, hvS]
  rw [hnone, ← sum_sdiff hsub, ← sum_sdiff (f := fun f => if G.Crosses (old S) f then 1 else 0) hsub,
    sum_pair h12, sum_pair h12]
  have hrest : (∑ f ∈ G.edges \ {e₁, e₂}, if (G.split v hv e₁ e₂).Crosses S (some f) then 1 else 0)
      = ∑ f ∈ G.edges \ {e₁, e₂}, if G.Crosses (old S) f then 1 else 0 := by
    refine sum_congr rfl fun f hf => ?_
    simp only [mem_sdiff, mem_insert, mem_singleton] at hf
    simp only [Crosses, split, Option.elim, hf.2, false_and, ite_false, hold]
  have hpair : ∀ f, (f = e₁ ∨ f = e₂) → f ∈ G.cut G.edges {v} →
      (if (G.split v hv e₁ e₂).Crosses S (some f) then 1 else 0) +
        2 * (if f ∈ G.star v (old S) then 1 else 0) =
      (if G.Crosses (old S) f then 1 else 0) + 1 := by
    intro f hf hfc
    have hst : f ∈ G.star v (old S) ↔ G.Crosses (old S) f := by rw [star, mem_cut]; simp [hfc]
    simp only [hst]
    obtain ⟨u, hu, huv⟩ := exists_end hfc
    rcases hu with ⟨a, b⟩ | ⟨a, b⟩ <;>
      simp only [Crosses, split, Option.elim, hf, a, b, huv, and_true, and_false, ite_true,
        ite_false, hold, hn, hvS] <;>
      by_cases hus : some u ∈ S <;> simp [hus]
  have g1 := hpair e₁ (Or.inl rfl) h1
  have g2 := hpair e₂ (Or.inr rfl) h2
  rw [hrest]
  omega

/-- Splitting a good pair preserves 3-edge-connectivity, and every cut that separates the new vertex
from `v` contains the new edge. -/
theorem split_three (h3 : G.ThreeEdgeConnected) (hd : 4 ≤ (G.cut G.edges {v}).card)
    (h1 : e₁ ∈ G.cut G.edges {v}) (h2 : e₂ ∈ G.cut G.edges {v}) (h12 : e₁ ≠ e₂)
    (hgood : ∀ A ⊆ G.verts.erase v, A ≠ G.verts.erase v → e₁ ∈ G.star v A → e₂ ∈ G.star v A →
        (G.inner v A).card ≤ 1 → 4 ≤ (G.cut G.edges A).card) :
    (G.split v hv e₁ e₂).ThreeEdgeConnected := by
  have hold : ∀ (S : Finset (Option V)) w, w ∈ old S ↔ some w ∈ S := fun S w => by simp [old]
  -- shores that contain the new vertex but not `v`
  have sep : ∀ S ⊆ (G.split v hv e₁ e₂).verts, none ∈ S → some v ∉ S →
      3 ≤ ((G.split v hv e₁ e₂).cut (G.split v hv e₁ e₂).edges S).card := by
    intro S hS hn hvS
    have key := split_cut_sep (hv := hv) h1 h2 h12 hn hvS
    set A := old S with hA
    have hAv : A ⊆ G.verts.erase v := fun w hw => by
      rw [hA, hold] at hw
      refine mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl; exact hvS hw
      · simpa [split] using hS hw
    have hvA : v ∉ A := fun h => by have := hAv h; simp at this
    have hstar_le : (if e₁ ∈ G.star v A then 1 else 0) + (if e₂ ∈ G.star v A then 1 else 0)
        ≤ (G.star v A).card := by
      have hinj : (({e₁, e₂} : Finset E).filter (· ∈ G.star v A)).card ≤ (G.star v A).card :=
        card_le_card fun f hf => (mem_filter.1 hf).2
      rwa [card_filter, sum_pair h12] at hinj
    have hcA := inner_add_star (G := G) v A
    rcases A.eq_empty_or_nonempty with h0 | hne
    · have : ∀ f, f ∉ G.star v A := fun f => by rw [h0]; simp [star, Crosses]
      simp only [this, ite_false] at key
      omega
    have hc3 := h3 A (hAv.trans (erase_subset _ _)) hne fun h => hvA (h ▸ hv)
    by_cases hAW : A = G.verts.erase v
    · -- the far side is `v` alone, which keeps degree at least two and the new edge
      have : (G.cut G.edges A).card = (G.cut G.edges {v}).card := by
        rw [hAW, ← sdiff_singleton_eq_erase, cut_compl le_rfl]
      split_ifs at key <;> omega
    · by_cases i1 : e₁ ∈ G.star v A <;> by_cases i2 : e₂ ∈ G.star v A <;>
        simp only [i1, i2, ite_true, ite_false] at key hstar_le
      · by_cases hi : (G.inner v A).card ≤ 1
        · have := hgood A hAv hAW i1 i2 hi
          omega
        · omega
      all_goals omega
  intro S hS hne hnv
  by_cases hsame : none ∈ S ↔ some v ∈ S
  · change 3 ≤ ((G.split v hv e₁ e₂).cut (insertNone G.edges) S).card
    rw [split_cut_same hsame, card_map]
    refine h3 (old S) (fun w hw => ?_) ?_ fun h => hnv ?_
    · rw [hold] at hw; simpa [split] using hS hw
    · obtain ⟨w, hw⟩ := hne
      rcases w with - | w
      · exact ⟨v, (hold S v).2 (hsame.1 hw)⟩
      · exact ⟨w, (hold S w).2 hw⟩
    · refine Subset.antisymm hS fun w hw => ?_
      rcases w with - | w
      · rw [hsame, ← hold, h]; exact hv
      · rw [← hold, h]; simpa [split] using hw
  · by_cases hn : none ∈ S
    · exact sep S hS hn (by tauto)
    · rw [← cut_compl le_rfl]
      have hvm : some v ∈ (G.split v hv e₁ e₂).verts := by simpa [split] using hv
      have hvS : some v ∈ S := by tauto
      exact sep _ sdiff_subset (by simp [split, hn]) (by simp [hvS])

theorem split_degree_new (h1 : e₁ ∈ G.cut G.edges {v}) (h2 : e₂ ∈ G.cut G.edges {v})
    (h12 : e₁ ≠ e₂) :
    ((G.split v hv e₁ e₂).cut (G.split v hv e₁ e₂).edges {none}).card = 3 := by
  have := split_cut_sep (hv := hv) (S := {none}) h1 h2 h12 (by simp) (by simp)
  have h0 : old ({none} : Finset (Option V)) = ∅ := by ext; simp [old]
  have h3 : ∀ F, G.cut F ∅ = ∅ := fun F => by ext; simp [Crosses]
  simpa [h0, star, h3] using this

theorem split_degree_other {u : V} (hu : u ≠ v) :
    ((G.split v hv e₁ e₂).cut (G.split v hv e₁ e₂).edges {some u}).card =
      (G.cut G.edges {u}).card := by
  have h0 : old ({some u} : Finset (Option V)) = {u} := by ext w; simp [old]
  change ((G.split v hv e₁ e₂).cut (insertNone G.edges) _).card = _
  rw [split_cut_same (by simp [hu.symm]), card_map, h0]

theorem split_degree_old (h1 : e₁ ∈ G.cut G.edges {v})
    (h2 : e₂ ∈ G.cut G.edges {v}) (h12 : e₁ ≠ e₂) :
    ((G.split v hv e₁ e₂).cut (G.split v hv e₁ e₂).edges {some v}).card + 1 =
      (G.cut G.edges {v}).card := by
  rw [← cut_compl le_rfl]
  have key := split_cut_sep (hv := hv) (S := (G.split v hv e₁ e₂).verts \ {some v}) h1 h2 h12
    (by simp [split]) (by simp)
  have h0 : old ((G.split v hv e₁ e₂).verts \ {some v}) = G.verts \ {v} := by
    ext w; simp [old, split]
  rw [h0, cut_compl (G := G) le_rfl] at key
  have hs : ∀ f ∈ G.cut G.edges {v}, f ∈ G.star v (G.verts \ {v}) := by
    intro f hf
    have : f ∈ G.cut G.edges (G.verts \ {v}) := by rw [cut_compl le_rfl]; exact hf
    exact mem_cut.2 ⟨hf, (mem_cut.1 this).2⟩
  simp only [hs _ h1, hs _ h2, ite_true] at key
  omega

end Multigraph

/-- **Three-edge-connected inputs of any degrees.** If every 3-edge cut contains a free edge, there
is a law that keeps every free label and omits every paid label with probability exactly `1/4`. -/
theorem threeEdgeConnected_law : ∀ (n : ℕ) {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (M : Finset E), ∑ u ∈ G.verts, ((G.cut G.edges {u}).card - 3) = n →
    2 ≤ G.verts.card → G.Loopless → G.ThreeEdgeConnected → M ⊆ G.edges →
    (∀ S ⊆ G.verts, S.Nonempty → S ≠ G.verts → (G.cut G.edges S).card = 3 →
      ¬ G.cut G.edges S ⊆ M) →
    HasLaw G M fun _ => 1 / 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E _ _ G M hn h2 hl h3 hM hfree
  have hsing : ∀ u ∈ G.verts, ({u} : Finset V) ⊆ G.verts ∧ ({u} : Finset V) ≠ G.verts := by
    intro u hu
    refine ⟨singleton_subset_iff.2 hu, fun h => ?_⟩
    rw [← h, card_singleton] at h2; omega
  have hdeg : ∀ u ∈ G.verts, 3 ≤ (G.cut G.edges {u}).card := fun u hu =>
    h3 _ (hsing u hu).1 (singleton_nonempty u) (hsing u hu).2
  by_cases hbig : ∃ v ∈ G.verts, 4 ≤ (G.cut G.edges {v}).card
  · obtain ⟨v, hv, hd⟩ := hbig
    obtain ⟨e₁, h1, e₂, h2', h12, hgood⟩ := exists_good_pair h3 hv (by omega)
    set G' := G.split v hv e₁ e₂ with hG'
    have h3' : G'.ThreeEdgeConnected := split_three h3 hd h1 h2' h12 hgood
    have hold : ∀ (S : Finset (Option V)) w, w ∈ old S ↔ some w ∈ S := fun S w => by simp [old]
    have hMs : ∀ f, f ∈ M.map Function.Embedding.some → f ≠ none := by
      rintro f hf rfl; simp at hf
    have hlaw : HasLaw G' (M.map Function.Embedding.some) fun _ => 1 / 4 := by
      refine ih _ ?_ G' _ rfl ?_ (split_loopless hl) h3' ?_ ?_
      · change ∑ u ∈ insertNone G.verts, _ < n
        rw [sum_insertNone, split_degree_new h1 h2' h12, ← hn]
        simp only [le_refl, Nat.sub_eq_zero_of_le, zero_add]
        refine sum_lt_sum (fun u hu => ?_) ⟨v, hv, ?_⟩
        · by_cases huv : u = v
          · subst huv
            have := split_degree_old (hv := hv) h1 h2' h12
            rw [← hG'] at this
            omega
          · rw [split_degree_other huv]
        · have := split_degree_old (hv := hv) h1 h2' h12
          rw [← hG'] at this
          omega
      · change 2 ≤ (insertNone G.verts).card
        rw [card_insertNone]; omega
      · intro f hf
        obtain ⟨f, hf', rfl⟩ := mem_map.1 hf
        simpa [hG', split] using hM hf'
      · intro S hS hne hnv hS3 hSM
        by_cases hsame : none ∈ S ↔ some v ∈ S
        · change (G'.cut (insertNone G.edges) S).card = 3 at hS3
          change G'.cut (insertNone G.edges) S ⊆ _ at hSM
          rw [hG', split_cut_same hsame, card_map] at hS3
          rw [hG', split_cut_same hsame, map_subset_map] at hSM
          refine hfree (old S) (fun w hw => ?_) ?_ (fun h => hnv ?_) hS3 hSM
          · rw [hold] at hw; simpa [hG', split] using hS hw
          · obtain ⟨w, hw⟩ := hne
            rcases w with - | w
            · exact ⟨v, (hold S v).2 (hsame.1 hw)⟩
            · exact ⟨w, (hold S w).2 hw⟩
          · refine Subset.antisymm hS fun w hw => ?_
            rcases w with - | w
            · rw [hsame, ← hold, h]; exact hv
            · rw [← hold, h]; simpa [hG', split] using hw
        · refine hMs none (hSM (mem_cut.2 ⟨by simp [hG', split], ?_⟩)) rfl
          simpa [Crosses, hG', split] using hsame
    -- pull the law back
    obtain ⟨Ω, i, p, D, a1, a2, a3, a4⟩ := hlaw
    refine ⟨Ω, i, p, fun ω => eraseNone (D ω), a1, a2, fun ω hω => ?_, fun e he => ?_⟩
    · obtain ⟨b1, b2⟩ := a3 ω hω
      refine ⟨fun f hf => ?_, fun S hS hne hnv => ?_⟩
      · simpa using b1 (mem_eraseNone.1 hf)
      · -- the lifted shore keeps the new vertex with `v`
        set S' : Finset (Option V) :=
          S.map Function.Embedding.some ∪ (if v ∈ S then {none} else ∅) with hS'
        have m1 : ∀ w, some w ∈ S' ↔ w ∈ S := fun w => by
          rw [hS']; split_ifs <;> simp
        have m2 : none ∈ S' ↔ v ∈ S := by rw [hS']; split_ifs with h <;> simp [h]
        have hS'sub : S' ⊆ G'.verts := by
          intro w hw
          rcases w with - | w
          · simp [hG', split]
          · simpa [hG', split] using hS ((m1 w).1 hw)
        have := b2 S' hS'sub (by obtain ⟨w, hw⟩ := hne; exact ⟨some w, (m1 w).2 hw⟩) fun h => by
          refine hnv (Subset.antisymm hS fun w hw => ?_)
          rw [← m1, h]; simpa [hG', split] using hw
        have hF : G'.edges \ D ω = insertNone (G.edges \ eraseNone (D ω)) := by
          ext f
          rcases f with - | f
          · have : none ∉ D ω := fun h => hMs none (b1 h) rfl
            simp [hG', split, this]
          · simp [hG', split]
        rw [hF, hG', split_cut_same (by rw [m1, m2]), card_map] at this
        have ho : old S' = S := by ext w; rw [hold, m1]
        rwa [ho] at this
    · rw [← a4 (some e) (by simpa using he)]
      refine sum_congr rfl fun ω _ => ?_
      simp only [mem_eraseNone]
  · -- the cubic case
    push Not at hbig
    have hcub : ∀ u ∈ G.verts, (G.cut G.edges {u}).card = 3 := fun u hu => by
      have := hdeg u hu; have := hbig u hu; omega
    obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < G.verts.card)
    refine balanced_law _ G M rfl h2 ⟨hl, hcub, h3⟩ hM ⟨w, hw, w, hw, fun u hu => ?_,
      fun S hS hS3 hSM => ?_⟩
    · exact absurd hu.2 (hfree _ (hsing u hu.1).1 (singleton_nonempty u) (hsing u hu.1).2
        (hcub u hu.1))
    · exact absurd hSM (hfree S hS.1 hS.proper.1 hS.proper.2 hS3)

end CrownJewels
