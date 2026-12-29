module

public import CrownJewels.AtomTheorem

/-!
# The second center and the exclusion lemma

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

Let `x, z` carry all uncovered vertices of a cubic atom, let `e = xy` be a paid edge whose direction
is not forbidden, and let `y` have a second paid edge `f = yv` and a free edge `r = yw`. The second
choice `f` is *blocked* when `v = z`, or when an all-paid 4-edge cut has `v, z` on one side and `y`
with its other two neighbours `x, w` on the other. `exclusion` shows that if `f` is blocked, then
suppressing `e` creates no all-paid essential 3-edge cut.
-/

@[expose] public section

namespace CrownJewels

open Finset

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {M : Finset E}

/-- Two shores that agree off a cubic vertex `x`: only the three edges at `x` change status. -/
theorem cut_toggle (hl : G.Loopless) {x y₁ y₂ y₃ : V} {e₁ e₂ e₃ : E}
    (hcut : G.cut G.edges {x} = {e₁, e₂, e₃}) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (j1 : G.Joins e₁ x y₁) (j2 : G.Joins e₂ x y₂) (j3 : G.Joins e₃ x y₃) {S S' : Finset V}
    (hS : ∀ v, v ≠ x → (v ∈ S' ↔ v ∈ S)) :
    (G.cut G.edges S').card + ((if ¬ (x ∈ S ↔ y₁ ∈ S) then 1 else 0) +
      ((if ¬ (x ∈ S ↔ y₂ ∈ S) then 1 else 0) + (if ¬ (x ∈ S ↔ y₃ ∈ S) then 1 else 0))) =
    (G.cut G.edges S).card + ((if ¬ (x ∈ S' ↔ y₁ ∈ S') then 1 else 0) +
      ((if ¬ (x ∈ S' ↔ y₂ ∈ S') then 1 else 0) + (if ¬ (x ∈ S' ↔ y₃ ∈ S') then 1 else 0))) := by
  have hem : ({e₁, e₂, e₃} : Finset E) ⊆ G.edges := fun f hf => (mem_cut.1 (hcut ▸ hf)).1
  have key : ∀ S : Finset V, (G.cut G.edges S).card =
      (∑ f ∈ G.edges \ {e₁, e₂, e₃}, if G.Crosses S f then 1 else 0) +
      ((if ¬ (x ∈ S ↔ y₁ ∈ S) then 1 else 0) + ((if ¬ (x ∈ S ↔ y₂ ∈ S) then 1 else 0) +
        (if ¬ (x ∈ S ↔ y₃ ∈ S) then 1 else 0))) := by
    intro S
    rw [card_cut_eq_sum, ← sum_sdiff hem, sum_insert (by simp [h12, h13]),
      sum_insert (by simp [h23]), sum_singleton]
    simp only [j1.crosses, j2.crosses, j3.crosses]
  have hrest : (∑ f ∈ G.edges \ {e₁, e₂, e₃}, if G.Crosses S' f then 1 else 0)
      = ∑ f ∈ G.edges \ {e₁, e₂, e₃}, if G.Crosses S f then 1 else 0 := by
    refine sum_congr rfl fun f hf => ?_
    rw [mem_sdiff, ← hcut, mem_cut] at hf
    have h1 : ¬ G.Crosses {x} f := fun h => hf.2 ⟨hf.1, h⟩
    have h2 := hl f hf.1
    simp only [Crosses, mem_singleton, not_not] at h1
    have h3 : G.src f ≠ x := fun h => h2 (h.trans (h1.1 h).symm)
    have h4 : G.tgt f ≠ x := fun h => h2 ((h1.2 h).trans h.symm)
    simp only [Crosses, hS _ h3, hS _ h4]
  rw [key S', key S, hrest]
  omega

/-- The second choice at `y` is blocked: `v = z`, or an all-paid 4-edge cut has `v, z` on one side
and `y` with its other two neighbours on the other. -/
def Blocked (G : Multigraph V E) (M : Finset E) (y z v x w : V) : Prop :=
  v = z ∨ G.Forbidden M y z v x w

/-- A vertex of a 4-edge shore in an atom cannot send two edges out, unless the shore has at most two
vertices. Here `S` contains `x` and one further pair, and the complement has two vertices. -/
theorem CubicAtom.not_two_leave (hG : G.CubicAtom) {x y₁ y₂ y₃ : V} {e₁ e₂ e₃ : E}
    (hcut : G.cut G.edges {x} = {e₁, e₂, e₃}) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (j1 : G.Joins e₁ x y₁) (j2 : G.Joins e₂ x y₂) (j3 : G.Joins e₃ x y₃)
    {S : Finset V} (hS : S ⊆ G.verts) (h4 : (G.cut G.edges S).card = 4) (hx : x ∈ S)
    (h1 : y₁ ∉ S) (h2 : y₂ ∉ S) (hy₁ : y₁ ∈ G.verts) (hy₂ : y₂ ∈ G.verts) (hy : y₁ ≠ y₂)
    {p q : V} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) (hpx : p ≠ x) (hqx : q ≠ x) : False := by
  have hne1 : y₁ ≠ x := fun h => h1 (h ▸ hx)
  have hne2 : y₂ ≠ x := fun h => h2 (h ▸ hx)
  have key := cut_toggle hG.loopless hcut h12 h13 h23 j1 j2 j3 (S := S) (S' := S.erase x)
    fun v hv => by simp [hv]
  have hess : G.Essential (S.erase x) :=
    ⟨(erase_subset _ _).trans hS,
      one_lt_card.2 ⟨p, mem_erase.2 ⟨hpx, hp⟩, q, mem_erase.2 ⟨hqx, hq⟩, hpq⟩,
      one_lt_card.2 ⟨y₁, by simp [hy₁, h1], y₂, by simp [hy₂, h2], hy⟩⟩
  have := hG.four_le hess
  by_cases h3 : y₃ ∈ S <;> by_cases h3' : y₃ = x <;> simp [hx, h1, h2, h3, h3', h4] at key <;> omega

/-- **Exclusion lemma, cut form.** If the direction `x → y` is not forbidden and the second choice
`y → v` is blocked, then no all-paid 4-edge cut separates `y, v` from `x` and its other two
neighbours `a, b`. -/
theorem exclusion_cut (hG : G.CubicAtom) {x y z a b v w : V} {e k g r f : E}
    (h : G.Config x y a b w v e k g r f) (hx : G.Uncovered M x)
    (hz : ∀ u, G.Uncovered M u → u = x ∨ u = z)
    (hadm : ¬ G.Forbidden M x z y a b) (hbl : G.Blocked M y z v x w) {P : Finset V}
    (hP : P ⊆ G.verts) (hP4 : (G.cut G.edges P).card = 4) (hPM : G.cut G.edges P ⊆ M)
    (hyP : y ∈ P) (hvP : v ∈ P) (hxP : x ∉ P) (haP : a ∉ P) (hbP : b ∉ P) :
    False := by
  -- admissibility of `e` puts `z` outside `P`
  have hzP : z ∉ P := fun hzP => hadm ⟨P, hP, hP4, hPM, hzP, hxP, hyP, haP, hbP⟩
  rcases hbl with rfl | ⟨T, hT, hT4, hTM, hzT, hyT, hvT, hxT, hwT⟩
  · exact hzP hvP
  obtain ⟨mx, my, ma, mb, mw, mv⟩ := h.mem_verts
  have hvz : v ≠ z := fun h' => hzP (h' ▸ hvP)
  have hcv : ¬ G.Uncovered M v := fun h' => (hz v h').elim h.dx hvz
  have mz : z ∈ G.verts := hT hzT
  -- the corner `B = P ∩ T` contains `v` and a free neighbour of `v`
  obtain ⟨v', mv', hv'v, -, hv'⟩ := exists_free_nbr hG.loopless mv hcv
  have hv'P := (hv' P hPM).1 hvP
  have hv'T := (hv' T hTM).1 hvT
  have dB : 4 ≤ (G.cut G.edges (P ∩ T)).card := hG.four_le ⟨inter_subset_left.trans hP,
    one_lt_card.2 ⟨v, mem_inter.2 ⟨hvP, hvT⟩, v', mem_inter.2 ⟨hv'P, hv'T⟩, hv'v.symm⟩,
    one_lt_card.2 ⟨x, by simp [mx, hxP], y, by simp [my, hyT], h.xy⟩⟩
  -- the corner `A` outside both shores contains `x`
  set A := G.verts \ (P ∪ T) with hA
  have memA : ∀ u, u ∈ A ↔ u ∈ G.verts ∧ u ∉ P ∧ u ∉ T := fun u => by simp [hA]
  have hxA : x ∈ A := (memA x).2 ⟨mx, hxP, hxT⟩
  have hyA : y ∉ A := fun h' => ((memA y).1 h').2.1 hyP
  have hvA : v ∉ A := fun h' => ((memA v).1 h').2.1 hvP
  have hTc4 : (G.cut G.edges (G.verts \ T)).card = 4 := by rw [cut_compl le_rfl, hT4]
  -- at most one edge at `x` leaves the shore opposite to `T`
  have hab : a ∉ T ∨ b ∉ T := by
    by_contra hcon
    push Not at hcon
    refine hG.not_two_leave (x := x) (y₁ := a) (y₂ := b) (y₃ := y) (e₁ := k) (e₂ := g) (e₃ := e)
      (by rw [h.hx]; ext; simp; tauto) h.kg h.ek.symm h.eg.symm h.hk h.hg h.he
      (S := G.verts \ T) sdiff_subset hTc4 (by simp [mx, hxT]) (by simp [hcon.1])
      (by simp [hcon.2]) ma mb h.ab (p := y) (q := w) (by simp [my, hyT]) (by simp [mw, hwT])
      h.cy.symm h.xy.symm h.cx
  -- so `A` contains a covered neighbour of `x` and its free neighbour
  have big : ∀ u ∈ G.verts, u ≠ x → u ∉ P → u ∉ T →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ p ≠ x ∧ q ≠ x := by
    intro u mu hux huP huT
    have hcu : ¬ G.Uncovered M u := fun h' => (hz u h').elim hux fun h'' => huT (h'' ▸ hzT)
    obtain ⟨u', mu', hu'u, hcu', hu'⟩ := exists_free_nbr hG.loopless mu hcu
    exact ⟨u, (memA u).2 ⟨mu, huP, huT⟩, u', (memA u').2 ⟨mu', fun h' => huP ((hu' P hPM).2 h'),
      fun h' => huT ((hu' T hTM).2 h')⟩, hu'u.symm, hux, fun h' => hcu' (h' ▸ hx)⟩
  obtain ⟨p, hpA, q, hqA, hpq, hpx, hqx⟩ : ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ p ≠ x ∧ q ≠ x :=
    hab.elim (big a ma h.ax haP) (big b mb h.bx hbP)
  have hAess : G.Essential A := ⟨sdiff_subset, one_lt_card.2 ⟨p, hpA, q, hqA, hpq⟩,
    one_lt_card.2 ⟨y, by simp [my, hyA], v, by simp [mv, hvA], h.dy.symm⟩⟩
  have dA := hG.four_le hAess
  have hun := (G.uncross P T).2
  rw [hP4, hT4, ← hA] at hun
  have dA4 : (G.cut G.edges A).card = 4 := by omega
  -- `xy` leaves `A`, so both other neighbours of `x` stay inside
  have haA : a ∈ A := by
    by_contra hcon
    exact hG.not_two_leave h.hx h.ek h.eg h.kg h.he h.hk h.hg sdiff_subset dA4 hxA hyA hcon my ma
      h.ay.symm hpA hqA hpq hpx hqx
  have hbA : b ∈ A := by
    by_contra hcon
    refine hG.not_two_leave (y₃ := a) (by rw [h.hx]; ext; simp; tauto) h.eg h.ek h.kg.symm h.he
      h.hg h.hk sdiff_subset dA4 hxA hyA hcon my mb h.by.symm hpA hqA hpq hpx hqx
  -- the complement of `A` shows that `x → y` was forbidden
  refine hadm ⟨G.verts \ A, sdiff_subset, by rw [cut_compl le_rfl, dA4], ?_, ?_, by simp [hxA],
    by simp [my, hyA], by simp [haA], by simp [hbA]⟩
  · rw [cut_compl le_rfl]
    intro i hi
    rw [mem_cut] at hi
    by_contra hiM
    have h1 : ¬ G.Crosses P i := fun h' => hiM (hPM (mem_cut.2 ⟨hi.1, h'⟩))
    have h2 : ¬ G.Crosses T i := fun h' => hiM (hTM (mem_cut.2 ⟨hi.1, h'⟩))
    apply hi.2
    have m1 := G.src_mem i hi.1
    have m2 := G.tgt_mem i hi.1
    simp only [Crosses, not_not] at h1 h2
    simp only [memA, m1, m2, h1, h2]
  · refine mem_sdiff.2 ⟨mz, fun h' => ((memA z).1 h').2.2 hzT⟩

/-- Suppressing `e = xy` creates an all-paid essential 3-edge cut only from an all-paid 4-edge cut of
`G` that separates `y, c, d` from `x, a, b`. -/
theorem Config.no_paid_cut (hG : G.CubicAtom) {x y a b c d : V} {e k g k' g' : E}
    (h : G.Config x y a b c d e k g k' g') (heM : e ∈ M)
    (hno : ∀ P ⊆ G.verts, (G.cut G.edges P).card = 4 → G.cut G.edges P ⊆ M → y ∈ P → c ∈ P →
      d ∈ P → x ∉ P → a ∉ P → b ∉ P → False) {S : Finset V}
    (hS : (h.suppress hG.loopless).Essential S)
    (hS3 : ((h.suppress hG.loopless).cut (h.suppress hG.loopless).edges S).card = 3) :
    ¬ (h.suppress hG.loopless).cut (h.suppress hG.loopless).edges S ⊆ M := by
  intro hSM
  -- the shore that contains the far ends of the arms at `y`
  have main : ∀ S ⊆ (h.suppress hG.loopless).verts,
      ((h.suppress hG.loopless).cut (h.suppress hG.loopless).edges S).card = 3 →
      (h.suppress hG.loopless).cut (h.suppress hG.loopless).edges S ⊆ M →
      a ∉ S → b ∉ S → c ∈ S → d ∈ S → False := by
    intro S hS hS3 hSM ha hb hc hd
    obtain ⟨l1, l2⟩ := h.lift_four_cut hG.loopless hS hS3 ha hb hc hd
    have hxS : x ∉ S := fun h' => ((h.mem_sup_verts hG.loopless).1 (hS h')).2.1 rfl
    refine hno (insert y S)
      (insert_subset h.mem_verts.2.1 fun u hu => ((h.mem_sup_verts hG.loopless).1 (hS hu)).1) l1
      (l2.trans (insert_subset heM hSM)) (mem_insert_self _ _) (mem_insert_of_mem hc)
      (mem_insert_of_mem hd) ?_ ?_ ?_
    · simp [h.xy, hxS]
    · simp [h.ay, ha]
    · simp [h.by, hb]
  obtain ⟨-, -, mc, md⟩ := h.abcd_mem hG.loopless
  rcases h.separates hG.loopless hG hS hS3 with ⟨u1, u2, u3, u4⟩ | ⟨u1, u2, u3, u4⟩
  · exact main _ sdiff_subset (by rw [cut_compl le_rfl, hS3]) (by rw [cut_compl le_rfl]; exact hSM)
      (by simp [u1]) (by simp [u2]) (by simp [mc, u3]) (by simp [md, u4])
  · exact main S hS.1 hS3 hSM u1 u2 u3 u4

/-- Exchange the names of the two arms at `y`. The shortcut at `y` is then called `k'`. -/
theorem Config.swapR {x y a b c d : V} {e k g k' g' : E}
    (h : G.Config x y a b c d e k g k' g') : G.Config x y a b d c e k g g' k' :=
  ⟨h.xy, h.he, h.hk, h.hg, h.hg', h.hk', h.hx, by rw [h.hy]; ext; simp; tauto, h.ek, h.eg, h.kg,
    h.eg', h.ek', h.kg'.symm, h.kg1, h.kk, h.gg, h.gk, h.ax, h.ay, h.bx, h.by, h.dx, h.dy, h.cx,
    h.cy, h.ab, h.cd.symm⟩

/-- **Exclusion lemma (§1.3).** Let `e = xy` be a paid edge at an uncovered vertex whose direction is
not forbidden, and let `z` be the only other vertex that may be uncovered. If the second choice
`f = yv` is blocked, then suppressing `e` creates no all-paid essential 3-edge cut. -/
theorem exclusion (hG : G.CubicAtom) {x y z a b v w : V} {e k g r f : E}
    (h : G.Config x y a b w v e k g r f) (hx : G.Uncovered M x)
    (hz : ∀ u, G.Uncovered M u → u = x ∨ u = z)
    (hadm : ¬ G.Forbidden M x z y a b) (hbl : G.Blocked M y z v x w) {S : Finset V}
    (hS : (h.suppress hG.loopless).Essential S)
    (hS3 : ((h.suppress hG.loopless).cut (h.suppress hG.loopless).edges S).card = 3) :
    ¬ (h.suppress hG.loopless).cut (h.suppress hG.loopless).edges S ⊆ M :=
  h.no_paid_cut hG (hx.2 (by rw [h.hx]; simp))
    (fun _ h1 h2 h3 h4 _ h6 => exclusion_cut hG h hx hz hadm hbl h1 h2 h3 h4 h6) hS hS3

/-- The exclusion lemma when the shortcut at `y` carries the label of the free arm. -/
theorem exclusion_swap (hG : G.CubicAtom) {x y z a b v w : V} {e k g r f : E}
    (h : G.Config x y a b w v e k g r f) (hx : G.Uncovered M x)
    (hz : ∀ u, G.Uncovered M u → u = x ∨ u = z)
    (hadm : ¬ G.Forbidden M x z y a b) (hbl : G.Blocked M y z v x w) {S : Finset V}
    (hS : (h.swapR.suppress hG.loopless).Essential S)
    (hS3 : ((h.swapR.suppress hG.loopless).cut (h.swapR.suppress hG.loopless).edges S).card = 3) :
    ¬ (h.swapR.suppress hG.loopless).cut (h.swapR.suppress hG.loopless).edges S ⊆ M :=
  h.swapR.no_paid_cut hG (hx.2 (by rw [h.hx]; simp))
    (fun _ h1 h2 h3 h4 h5 _ => exclusion_cut hG h hx hz hadm hbl h1 h2 h3 h4 h5) hS hS3

end Multigraph

end CrownJewels
