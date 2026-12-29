module

public import CrownJewels.ForbiddenDirection

/-!
# The rate-1/4 law on cubic atoms with at most two uncovered vertices

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

`atom_law` is the atom theorem (Theorem A). It is proved for the larger class of loopless cubic
3-edge-connected multigraphs with a *balanced* free/paid partition: there are two vertices `p, q`
such that every uncovered vertex is `p` or `q`, and every all-paid essential 3-edge cut separates
`p` from `q`. This property passes to both caps of any 3-edge cut (`Balanced.cap`) and to the
suppressed graph, so the induction needs no ordering of the 3-edge cuts.
-/

@[expose] public section

namespace CrownJewels

open Finset Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {M : Finset E}

namespace Multigraph

/-- Two vertices carry all uncovered vertices and are separated by every all-paid essential
3-edge cut. -/
def Balanced (G : Multigraph V E) (M : Finset E) : Prop :=
  ∃ p ∈ G.verts, ∃ q ∈ G.verts, (∀ v, G.Uncovered M v → v = p ∨ v = q) ∧
    ∀ S, G.Essential S → (G.cut G.edges S).card = 3 → G.cut G.edges S ⊆ M → (p ∈ S ↔ q ∉ S)

/-- Balance passes to the caps of a 3-edge cut. -/
theorem Balanced.cap (h : G.Balanced M) {S : Finset V} (hS : G.Essential S)
    (h3 : (G.cut G.edges S).card = 3) {r : V} (hr : r ∈ G.verts) (hrS : r ∉ S) :
    (G.cap S r).Balanced (M ∩ (G.cap S r).edges) := by
  obtain ⟨p, hp, q, hq, hu, hsep⟩ := h
  have hmem : ∀ v, (if v ∈ S then v else r) ∈ (G.cap S r).verts := fun v => by
    simp only [Multigraph.cap]; split_ifs with h <;> simp [h]
  refine ⟨_, hmem p, _, hmem q, fun v hv => ?_, fun T hT hT3 hTM => ?_⟩
  · obtain ⟨hv1, hv2⟩ := hv
    rw [cap_cut_edges] at hv2
    rcases mem_insert.1 hv1 with rfl | hvS
    · rw [lift_singleton_cap hrS, cut_compl le_rfl] at hv2
      have := hsep S hS h3 (hv2.trans inter_subset_left)
      by_cases h : p ∈ S
      · right; rw [ite_eq_right (this.1 h)]
      · left; rw [ite_eq_right h]
    · rw [lift_singleton_mem hrS hvS] at hv2
      rcases hu v ⟨hS.1 hvS, hv2.trans inter_subset_left⟩ with rfl | rfl
      · left; rw [ite_eq_left hvS]
      · right; rw [ite_eq_left hvS]
  · rw [cap_cut_edges] at hT3 hTM
    have h2 := two_le_lift (G := G) (r := r) hS.1 hS.2.2 hT.1 hT.2.1 hT.2.2
    have := hsep _ ⟨lift_subset hS.1 T, h2.1, h2.2⟩ hT3 (hTM.trans inter_subset_left)
    have hl : ∀ v ∈ G.verts, (v ∈ G.lift S r T ↔ (if v ∈ S then v else r) ∈ T) := fun v hv => by
      split_ifs with h
      · exact mem_lift_of_mem h
      · exact mem_lift_of_notMem hv h
    rw [← hl p hp, ← hl q hq]; exact this

/-- The other end of an edge at `x`. -/
theorem exists_end {x : V} {f : E} (h : f ∈ G.cut G.edges {x}) : ∃ a, G.Joins f x a ∧ a ≠ x := by
  rw [mem_cut, Crosses, mem_singleton, mem_singleton] at h
  by_cases h1 : G.src f = x
  · exact ⟨G.tgt f, Or.inl ⟨h1, rfl⟩, fun h2 => h.2 (by simp [h1, h2])⟩
  · exact ⟨G.src f, Or.inr ⟨rfl, by tauto⟩, h1⟩

theorem Joins.mem_cut_left {f : E} {u v : V} (h : G.Joins f u v) (hf : f ∈ G.edges) (hne : u ≠ v) :
    f ∈ G.cut G.edges {u} := by
  rw [mem_cut, h.crosses]; simp [hf, hne.symm]

/-- A cubic 3-edge-connected multigraph on at least three vertices has no parallel edges. -/
theorem Cubic3.no_parallel (hG : G.Cubic3) (hn : 3 ≤ G.verts.card) {f₁ f₂ : E} {u v : V}
    (h1 : f₁ ∈ G.edges) (h2 : f₂ ∈ G.edges) (j1 : G.Joins f₁ u v) (j2 : G.Joins f₂ u v) :
    f₁ = f₂ := by
  by_contra hne
  have huv : u ≠ v := by
    rintro rfl
    have := hG.loopless f₁ h1
    rcases j1 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact this (a.trans b.symm)
  obtain ⟨hu, hv⟩ := j1.mem h1
  have h3 := hG.conn {u, v} (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
    (by simp) (fun h => by rw [← h, card_pair huv] at hn; omega)
  have hsub : G.cut G.edges {u, v} ⊆
      (G.cut G.edges {u} \ {f₁, f₂}) ∪ (G.cut G.edges {v} \ {f₁, f₂}) := by
    intro f hf
    rw [mem_cut] at hf
    have a1 : f ≠ f₁ := by rintro rfl; exact (j1.crosses _).1 hf.2 (by simp)
    have a2 : f ≠ f₂ := by rintro rfl; exact (j2.crosses _).1 hf.2 (by simp)
    have := hf.2
    simp only [mem_union, mem_sdiff, mem_cut, hf.1, Crosses, mem_insert, mem_singleton, a1, a2,
      true_and, or_self, not_false_eq_true, and_true] at this ⊢
    tauto
  have hpair : ({f₁, f₂} : Finset E).card = 2 := card_pair hne
  have c1 : (G.cut G.edges {u} \ {f₁, f₂}).card = 1 := by
    rw [card_sdiff_of_subset, hG.cubic u hu, hpair]
    intro f hf; simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl
    exacts [j1.mem_cut_left h1 huv, j2.mem_cut_left h2 huv]
  have c2 : (G.cut G.edges {v} \ {f₁, f₂}).card = 1 := by
    rw [card_sdiff_of_subset, hG.cubic v hv, hpair]
    intro f hf; simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl
    exacts [j1.symm.mem_cut_left h1 huv.symm, j2.symm.mem_cut_left h2 huv.symm]
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- Name the third edge at a cubic vertex. -/
theorem exists_third {A : Finset E} (h : A.card = 3) {e k : E} (he : e ∈ A) (hk : k ∈ A)
    (hne : e ≠ k) : ∃ g, A = {e, k, g} ∧ e ≠ g ∧ k ≠ g := by
  have h1 : ((A.erase e).erase k).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, hk⟩), card_erase_of_mem he, h]
  obtain ⟨g, hg⟩ := card_eq_one.1 h1
  have hg' : g ∈ (A.erase e).erase k := by rw [hg]; simp
  simp only [mem_erase] at hg'
  refine ⟨g, ?_, hg'.2.1.symm, hg'.1.symm⟩
  ext f
  have : f ∈ (A.erase e).erase k ↔ f = g := by rw [hg]; simp
  simp only [mem_erase, mem_insert, mem_singleton] at this ⊢
  constructor
  · intro hf; tauto
  · rintro (rfl | rfl | rfl)
    exacts [he, hk, hg'.2.2]

/-- Build the configuration at an edge `e = xy`. -/
theorem Cubic3.exists_config (hG : G.Cubic3) (hn : 3 ≤ G.verts.card) {x y a b : V}
    {e k g k' g' : E} (he : G.Joins e x y) (hk : G.Joins k x a) (hg : G.Joins g x b)
    (hx : G.cut G.edges {x} = {e, k, g}) (hy : G.cut G.edges {y} = {e, k', g'})
    (ek : e ≠ k) (eg : e ≠ g) (kg : k ≠ g) (ek' : e ≠ k') (eg' : e ≠ g') (kg' : k' ≠ g') :
    ∃ c d, G.Config x y a b c d e k g k' g' := by
  have mx : ∀ {f}, f ∈ ({e, k, g} : Finset E) → f ∈ G.cut G.edges {x} := fun h => hx ▸ h
  have my : ∀ {f}, f ∈ ({e, k', g'} : Finset E) → f ∈ G.cut G.edges {y} := fun h => hy ▸ h
  have par := @Cubic3.no_parallel _ _ _ _ _ hG hn
  have ne : ∀ {f u v}, f ∈ G.edges → G.Joins f u v → u ≠ v := by
    rintro f u v hf hj rfl
    rcases hj with ⟨a, b⟩ | ⟨a, b⟩ <;> exact hG.loopless f hf (a.trans b.symm)
  obtain ⟨c, hc, cy⟩ := exists_end (my (f := k') (by simp))
  obtain ⟨d, hd, dy⟩ := exists_end (my (f := g') (by simp))
  have ee := (mem_cut.1 (mx (f := e) (by simp))).1
  have ek1 := (mem_cut.1 (mx (f := k) (by simp))).1
  have eg1 := (mem_cut.1 (mx (f := g) (by simp))).1
  have ek2 := (mem_cut.1 (my (f := k') (by simp))).1
  have eg2 := (mem_cut.1 (my (f := g') (by simp))).1
  have xy := ne ee he
  -- an edge at both `x` and `y` is `e`
  have both : ∀ f, f ∈ G.cut G.edges {x} → f ∈ G.cut G.edges {y} → f = e := by
    intro f h1 h2
    obtain ⟨w, hw, hwx⟩ := exists_end h1
    have h3 := (hw.crosses _).1 (mem_cut.1 h2).2
    have : w = y := by simp only [mem_singleton, xy, false_iff, not_not] at h3; exact h3
    exact par (mem_cut.1 h1).1 ee (this ▸ hw) he
  have ay : a ≠ y := by rintro rfl; exact ek (par ee ek1 he hk)
  have by' : b ≠ y := by rintro rfl; exact eg (par ee eg1 he hg)
  have cx : c ≠ x := by rintro rfl; exact ek' (par ee ek2 he hc.symm)
  have dx : d ≠ x := by rintro rfl; exact eg' (par ee eg2 he hd.symm)
  refine ⟨c, d, xy, he, hk, hg, hc, hd, hx, hy, ek, eg, kg, ek', eg', kg', ?_, ?_, ?_, ?_,
    (ne ek1 hk).symm, ay, (ne eg1 hg).symm, by', cx, cy, dx, dy, ?_, ?_⟩
  · rintro rfl; exact ek (both k (mx (by simp)) (my (by simp))).symm
  · rintro rfl; exact ek (both k (mx (by simp)) (my (by simp))).symm
  · rintro rfl; exact eg (both g (mx (by simp)) (my (by simp))).symm
  · rintro rfl; exact eg (both g (mx (by simp)) (my (by simp))).symm
  · rintro rfl; exact kg (par ek1 eg1 hk hg)
  · rintro rfl; exact kg' (par ek2 eg2 hc hd)

/-- Suppression creates an uncovered vertex only at the far end of a free arm that was merged with
a paid arm. -/
theorem Config.uncovered_suppress {x y a b c d : V} {e k g k' g' : E}
    (h : G.Config x y a b c d e k g k' g') (hl : G.Loopless) (he : e ∈ M) {v : V}
    (hv : (h.suppress hl).Uncovered (M \ {e, k, k'}) v) :
    G.Uncovered M v ∨ (v = a ∧ k ∉ M) ∨ (v = c ∧ k' ∉ M) := by
  obtain ⟨hv1, hv2⟩ := hv
  rw [h.mem_sup_verts] at hv1
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2, hc3⟩ := hcon
  have : ¬ G.cut G.edges {v} ⊆ M := fun h' => hc1 ⟨hv1.1, h'⟩
  obtain ⟨f, hf, hfM⟩ := not_subset.1 this
  rw [mem_cut] at hf
  have hin : f ∉ (h.suppress hl).cut (h.suppress hl).edges {v} := fun h' =>
    hfM (mem_sdiff.1 (hv2 h')).1
  have i1 : f ≠ e := fun h' => hfM (h' ▸ he)
  have hend : ∀ {f u w}, G.Joins f u w → G.Crosses {v} f → u ≠ v → w = v := by
    intro f u w hj hcr hu
    have := (hj.crosses _).1 hcr
    simp only [mem_singleton, hu, false_iff, not_not] at this
    exact this
  have i2 : f ≠ k := by
    rintro rfl; exact hfM (hc2 (hend h.hk hf.2 hv1.2.1.symm).symm)
  have i4 : f ≠ k' := by
    rintro rfl; exact hfM (hc3 (hend h.hk' hf.2 hv1.2.2.symm).symm)
  apply hin
  rw [mem_cut]
  refine ⟨by simp [Config.suppress, hf.1, i1, i2, i4], ?_⟩
  by_cases i3 : f = g
  · subst i3
    have := hend h.hg hf.2 hv1.2.1.symm
    simp [Crosses, Config.suppress, this.symm, h.ab]
  by_cases i5 : f = g'
  · subst i5
    have := hend h.hg' hf.2 hv1.2.2.symm
    simp [Crosses, Config.suppress, h.gg.symm, this.symm, h.cd]
  · have := hf.2
    simpa only [Crosses, Config.suppress, i3, i5, ite_false] using this

end Multigraph

/-- Omission rates are nonnegative. -/
theorem HasLaw.nonneg {ρ : E → ℚ} (h : HasLaw G M ρ) {e : E} (he : e ∈ M) : 0 ≤ ρ e := by
  obtain ⟨Ω, i, p, D, h1, h2, h3, h4⟩ := h
  rw [← h4 e he]
  exact sum_nonneg fun ω _ => by split_ifs; exacts [h1 ω, le_rfl]

/-- **Lifting a law through one suppression.** The rates of all labels other than `e` and the two
kept arms are unchanged, and `e` is omitted with probability at least `1 - 2q`. -/
theorem lift_law {x y a b c d : V} {e k g k' g' : E} (h : G.Config x y a b c d e k g k' g')
    (hl : G.Loopless) (hM : M ⊆ G.edges) (he : e ∈ M) {q : ℚ} (hq : 0 ≤ q)
    (hlaw : HasLaw (h.suppress hl) (M \ {e, k, k'}) fun _ => q) :
    ∃ ρ : E → ℚ, HasLaw G M ρ ∧ 1 - 2 * q ≤ ρ e ∧ ∀ f ∈ M, f ≠ e → f ≠ k → f ≠ k' → ρ f = q := by
  obtain ⟨Ω, i, p, D', h1, h2, h3, h4⟩ := hlaw
  set D : Ω → Finset E := fun ω => if g ∉ D' ω ∧ g' ∉ D' ω then insert e (D' ω) else D' ω with hD
  refine ⟨fun f => ∑ ω, if f ∈ D ω then p ω else 0, ⟨Ω, i, p, D, h1, h2, fun ω hω => ⟨?_, ?_⟩,
    fun _ _ => rfl⟩, ?_, fun f hf f1 f2 f3 => ?_⟩
  · have := (h3 ω hω).1.trans sdiff_subset
    simp only [hD]; split_ifs
    · exact insert_subset he this
    · exact this
  · refine h.lift_cutTwo hl ((h3 ω hω).1.trans fun f hf => ?_) (h3 ω hω).2
    rw [mem_sdiff] at hf
    exact mem_sdiff.2 ⟨hM hf.1, hf.2⟩
  · have hle : ∀ f, (∑ ω, if f ∈ D' ω then p ω else 0) ≤ q := by
      intro f
      by_cases hf : f ∈ M \ {e, k, k'}
      · exact (h4 f hf).le
      · refine (sum_eq_zero fun ω _ => ?_).trans_le hq
        split_ifs with hfD
        · by_contra hω; exact hf ((h3 ω hω).1 hfD)
        · rfl
    have hsum : ∑ ω, p ω ≤ (∑ ω, if e ∈ D ω then p ω else 0) +
        ((∑ ω, if g ∈ D' ω then p ω else 0) + ∑ ω, if g' ∈ D' ω then p ω else 0) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun ω _ => ?_
      have := h1 ω
      by_cases a1 : g ∈ D' ω <;> by_cases a2 : g' ∈ D' ω <;> by_cases a3 : e ∈ D ω <;>
        simp only [a1, a2, a3, ite_true, ite_false] <;>
        first | linarith | exact absurd (by simp [hD, a1, a2]) a3
    have := hle g
    have := hle g'
    linarith
  · refine Eq.trans (sum_congr rfl fun ω _ => ?_) (h4 f (by simp [hf, f1, f2, f3]))
    have : f ∈ D ω ↔ f ∈ D' ω := by simp only [hD]; split_ifs <;> simp [f1]
    simp only [this]

/-- Three omitted sets that cover all edges give rate `1/4`. -/
theorem law_of_three (D₁ D₂ D₃ : Finset E) (hcov : G.edges ⊆ D₁ ∪ D₂ ∪ D₃)
    (h1 : G.CutTwo (G.edges \ D₁)) (h2 : G.CutTwo (G.edges \ D₂)) (h3 : G.CutTwo (G.edges \ D₃))
    (hM : M ⊆ G.edges) : HasLaw G M fun _ => 1 / 4 := by
  have s : ∀ D, G.CutTwo (G.edges \ D) → HasLaw G M fun e => if e ∈ D ∩ M then 1 else 0 :=
    fun D h => HasLaw.single inter_subset_right
      (h.mono (sdiff_subset_sdiff le_rfl inter_subset_left))
  have := ((s D₁ h1).mix (s D₂ h2) (t := 1 / 2) (by norm_num) (by norm_num)).mix (s D₃ h3)
    (t := 2 / 3) (by norm_num) (by norm_num)
  refine this.pad (by norm_num) fun e he => ?_
  have hc := hcov (hM he)
  simp only [mem_union] at hc
  by_cases a1 : e ∈ D₁ <;> by_cases a2 : e ∈ D₂ <;> by_cases a3 : e ∈ D₃ <;>
    simp only [mem_inter, a1, a2, a3, he, and_true, ite_true, ite_false] <;>
    first | (exfalso; tauto) | norm_num

/-- Omitting one edge of a 3-edge-connected multigraph is harmless. -/
theorem cutTwo_sdiff_singleton (h : G.ThreeEdgeConnected) (e : E) : G.CutTwo (G.edges \ {e}) := by
  intro S h1 h2 h3
  have := h S h1 h2 h3
  rw [sdiff_singleton_eq_erase, cut_erase]
  have := pred_card_le_card_erase (s := G.cut G.edges S) (a := e)
  omega

/-- Two vertices joined by three parallel edges. -/
theorem law_two_vertices (hG : G.Cubic3) (hn : G.verts.card = 2) (hM : M ⊆ G.edges) :
    HasLaw G M fun _ => 1 / 4 := by
  obtain ⟨u, v, huv, hv⟩ := card_eq_two.1 hn
  have h3 := hG.cubic u (by simp [hv])
  obtain ⟨e₁, e₂, e₃, -, -, -, he⟩ := card_eq_three.1 h3
  refine law_of_three {e₁} {e₂} {e₃} (fun f hf => ?_) (cutTwo_sdiff_singleton hG.conn _)
    (cutTwo_sdiff_singleton hG.conn _) (cutTwo_sdiff_singleton hG.conn _) hM
  have h1 := G.src_mem f hf
  have h2 := G.tgt_mem f hf
  have h4 := hG.loopless f hf
  have : f ∈ G.cut G.edges {u} := by
    rw [mem_cut, Crosses, mem_singleton, mem_singleton]
    rw [hv, mem_insert, mem_singleton] at h1 h2
    refine ⟨hf, fun h => ?_⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h4 (h1.trans h2.symm)
    · exact huv ((h.1 h1).symm.trans h2)
    · exact huv ((h.2 h2).symm.trans h1)
    · exact h4 (h1.trans h2.symm)
  rw [he] at this
  simpa using this

/-- Two of the three directions at an uncovered vertex lead to covered neighbours and are not
forbidden. -/
theorem two_directions (hG : G.CubicAtom) (hn : 3 ≤ G.verts.card) {x z : V}
    (hx : G.Uncovered M x) (hz : ∀ v, G.Uncovered M v → v = x ∨ v = z) :
    ∃ e₁ e₂ g y₁ y₂ y₃, G.cut G.edges {x} = {e₁, e₂, g} ∧ e₁ ≠ e₂ ∧ e₁ ≠ g ∧ e₂ ≠ g ∧
      G.Joins e₁ x y₁ ∧ G.Joins e₂ x y₂ ∧ G.Joins g x y₃ ∧ ¬ G.Uncovered M y₁ ∧
      ¬ G.Uncovered M y₂ ∧ ¬ G.Forbidden M x z y₁ y₂ y₃ ∧ ¬ G.Forbidden M x z y₂ y₁ y₃ := by
  obtain ⟨f₁, f₂, f₃, h12, h13, h23, hc⟩ := card_eq_three.1 (hG.cubic x hx.1)
  have hm : ∀ f ∈ ({f₁, f₂, f₃} : Finset E), f ∈ G.cut G.edges {x} := fun f hf => hc ▸ hf
  obtain ⟨y₁, j1, n1⟩ := exists_end (hm f₁ (by simp))
  obtain ⟨y₂, j2, n2⟩ := exists_end (hm f₂ (by simp))
  obtain ⟨y₃, j3, n3⟩ := exists_end (hm f₃ (by simp))
  have he : ∀ f ∈ ({f₁, f₂, f₃} : Finset E), f ∈ G.edges := fun f hf => (mem_cut.1 (hm f hf)).1
  have hy12 : y₁ ≠ y₂ := by
    rintro rfl
    exact h12 (hG.toCubic3.no_parallel hn (he _ (by simp)) (he _ (by simp)) j1 j2)
  have hy13 : y₁ ≠ y₃ := by
    rintro rfl
    exact h13 (hG.toCubic3.no_parallel hn (he _ (by simp)) (he _ (by simp)) j1 j3)
  have hy23 : y₂ ≠ y₃ := by
    rintro rfl
    exact h23 (hG.toCubic3.no_parallel hn (he _ (by simp)) (he _ (by simp)) j2 j3)
  have cov : ∀ v, v ≠ x → v ≠ z → ¬ G.Uncovered M v := fun v h1 h2 h3 =>
    (hz v h3).elim h1 h2
  have c13 : G.cut G.edges {x} = {f₁, f₃, f₂} := by rw [hc]; ext; simp; tauto
  have c23 : G.cut G.edges {x} = {f₂, f₃, f₁} := by rw [hc]; ext; simp; tauto
  have nf : ∀ {u v w}, v = z ∨ w = z → ¬ G.Forbidden M x z u v w := by
    rintro u v w h ⟨T, -, -, -, h4, -, -, h7, h8⟩
    rcases h with rfl | rfl
    exacts [h7 h4, h8 h4]
  by_cases z1 : y₁ = z
  · exact ⟨f₂, f₃, f₁, y₂, y₃, y₁, c23, h23, h12.symm, h13.symm, j2, j3, j1,
      cov _ n2 (z1 ▸ hy12.symm), cov _ n3 (z1 ▸ hy13.symm), nf (Or.inr z1), nf (Or.inr z1)⟩
  by_cases z2 : y₂ = z
  · exact ⟨f₁, f₃, f₂, y₁, y₃, y₂, c13, h13, h12, h23.symm, j1, j3, j2,
      cov _ n1 z1, cov _ n3 (z2 ▸ hy23.symm), nf (Or.inr z2), nf (Or.inr z2)⟩
  by_cases z3 : y₃ = z
  · exact ⟨f₁, f₂, f₃, y₁, y₂, y₃, hc, h12, h13, h23, j1, j2, j3,
      cov _ n1 z1, cov _ n2 z2, nf (Or.inr z3), nf (Or.inr z3)⟩
  have k1 := cov _ n1 z1
  have k2 := cov _ n2 z2
  have k3 := cov _ n3 z3
  have b12 := not_both_forbidden hG (z := z) hx hc h12 h13 h23 j1 j2 j3 k1 k2 k3
  have b13 := not_both_forbidden hG (z := z) hx c13 h13 h12 h23.symm j1 j3 j2 k1 k3 k2
  have b23 := not_both_forbidden hG (z := z) hx c23 h23 h12.symm h13.symm j2 j3 j1 k2 k3 k1
  by_cases F1 : G.Forbidden M x z y₁ y₂ y₃
  · refine ⟨f₂, f₃, f₁, y₂, y₃, y₁, c23, h23, h12.symm, h13.symm, j2, j3, j1, k2, k3, ?_, ?_⟩
    · exact fun h => b12 ⟨F1, h.swap⟩
    · exact fun h => b13 ⟨F1.swap, h.swap⟩
  · by_cases F2 : G.Forbidden M x z y₂ y₁ y₃
    · refine ⟨f₁, f₃, f₂, y₁, y₃, y₂, c13, h13, h12, h23.symm, j1, j3, j2, k1, k3, ?_, ?_⟩
      · exact fun h => F1 h.swap
      · exact fun h => b23 ⟨F2.swap, h.swap⟩
    · exact ⟨f₁, f₂, f₃, y₁, y₂, y₃, hc, h12, h13, h23, j1, j2, j3, k1, k2, F1, F2⟩

/-- A covered end of a paid edge has a free arm. -/
theorem exists_free_arm (hG : G.Cubic3) {y : V} (hy : y ∈ G.verts) (hc : ¬ G.Uncovered M y) {e : E}
    (he : e ∈ G.cut G.edges {y}) (heM : e ∈ M) :
    ∃ k g, k ∉ M ∧ G.cut G.edges {y} = {e, k, g} ∧ e ≠ k ∧ e ≠ g ∧ k ≠ g := by
  have : ¬ G.cut G.edges {y} ⊆ M := fun h => hc ⟨hy, h⟩
  obtain ⟨k, hk, hkM⟩ := not_subset.1 this
  have hek : e ≠ k := fun h => hkM (h ▸ heM)
  obtain ⟨g, h1, h2, h3⟩ := exists_third (hG.cubic y hy) he hk hek
  exact ⟨k, g, hkM, h1, hek, h2, h3⟩

/-- **The balanced cubic theorem.** Every loopless cubic 3-edge-connected multigraph with a balanced
free/paid partition has a law that keeps every free label and omits every paid label with
probability exactly `1/4`. -/
theorem balanced_law : ∀ (n : ℕ) (G : Multigraph V E) (M : Finset E), G.verts.card = n → 2 ≤ n →
    G.Cubic3 → M ⊆ G.edges → G.Balanced M → HasLaw G M fun _ => 1 / 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G M hn h2 hG hM hbal
  by_cases hess : ∃ S, G.Essential S ∧ (G.cut G.edges S).card = 3
  · -- split along an essential 3-edge cut
    obtain ⟨S, hS, h3⟩ := hess
    obtain ⟨r, hr⟩ := card_pos.1 (by have := hS.2.2; omega : 0 < (G.verts \ S).card)
    obtain ⟨r', hr'⟩ := hS.proper.1
    rw [mem_sdiff] at hr
    have hcard := card_sdiff_add_card_eq_card hS.1
    have hS' : G.Essential (G.verts \ S) := by
      refine ⟨sdiff_subset, hS.2.2, ?_⟩
      rw [Finset.sdiff_sdiff_eq_self hS.1]; exact hS.2.1
    have h3' : (G.cut G.edges (G.verts \ S)).card = 3 := by rw [cut_compl le_rfl, h3]
    have hrS' : r' ∉ G.verts \ S := by simp [hr']
    have s1 := hS.2.1
    have s2 := hS.2.2
    refine splice hr.1 hr.2 hr' h3 hM ?_ ?_
    · refine ih (insert r S).card ?_ _ _ rfl ?_ (hG.cap hS.1 hr.1 hr.2 h3) inter_subset_right
        (hbal.cap hS h3 hr.1 hr.2)
      · rw [card_insert_of_notMem hr.2]; omega
      · rw [card_insert_of_notMem hr.2]; omega
    · refine ih (insert r' (G.verts \ S)).card ?_ _ _ rfl ?_
        (hG.cap hS'.1 (hS.1 hr') hrS' h3') inter_subset_right (hbal.cap hS' h3' (hS.1 hr') hrS')
      · rw [card_insert_of_notMem hrS']; omega
      · rw [card_insert_of_notMem hrS']; omega
  have hA : G.CubicAtom := ⟨hG, fun S hS h3 => hess ⟨S, hS, h3⟩⟩
  rcases Nat.lt_or_ge n 3 with hlt | h3n
  · exact law_two_vertices hG (by omega) hM
  have h3v : 3 ≤ G.verts.card := by omega
  have hl := hG.loopless
  rcases M.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · refine (HasLaw.single (D := ∅) le_rfl fun S h1 h2 h3 => ?_).congr (by simp)
    rw [sdiff_empty]
    have := hG.conn S h1 h2 h3
    omega
  -- the common induction step: a law on `G` from a balanced suppressed graph
  have step : ∀ {x y a b c d : V} {e k g k' g' : E} (h : G.Config x y a b c d e k g k' g'),
      e ∈ M → (h.suppress hl).Balanced (M \ {e, k, k'}) →
      ∃ ρ : E → ℚ, HasLaw G M ρ ∧ 1 / 2 ≤ ρ e ∧
        ∀ f ∈ M, f ≠ e → f ≠ k → f ≠ k' → ρ f = 1 / 4 := by
    intro x y a b c d e k g k' g' h he hb
    have hc := h.card_verts hl
    obtain ⟨ma, mb, -, -⟩ := h.abcd_mem hl
    have h2' : 2 ≤ (h.suppress hl).verts.card := one_lt_card.2 ⟨a, ma, b, mb, h.ab⟩
    have hlaw := ih (h.suppress hl).verts.card (by omega) _ (M \ {e, k, k'}) rfl h2'
      (h.suppress_cubic3 hl hA) (sdiff_subset_sdiff hM le_rfl) hb
    obtain ⟨ρ, r1, r2, r3⟩ := lift_law h hl hM he (by norm_num) hlaw
    exact ⟨ρ, r1, by linarith, r3⟩
  by_cases hcov : ∃ x, G.Uncovered M x
  · -- Case 2: an uncovered vertex `x`
    obtain ⟨x, hx⟩ := hcov
    obtain ⟨z, hzv, hz⟩ : ∃ z ∈ G.verts, ∀ v, G.Uncovered M v → v = x ∨ v = z := by
      obtain ⟨p, hp, q, hq, hu, -⟩ := hbal
      rcases hu x hx with rfl | rfl
      · exact ⟨q, hq, hu⟩
      · exact ⟨p, hp, fun v hv => (hu v hv).symm⟩
    obtain ⟨e₁, e₂, g, y₁, y₂, y₃, hcut, h12, h1g, h2g, j1, j2, j3, c1, c2, F1, F2⟩ :=
      two_directions hA h3v hx hz
    -- one direction
    have dir : ∀ {e k : E} {y a : V}, G.cut G.edges {x} = {e, k, g} → e ≠ k → e ≠ g → k ≠ g →
        G.Joins e x y → G.Joins k x a → ¬ G.Uncovered M y → ¬ G.Forbidden M x z y a y₃ →
        ∃ ρ : E → ℚ, HasLaw G M ρ ∧ 1 / 2 ≤ ρ e ∧ ∀ f ∈ M, f ≠ e → f ≠ k → ρ f = 1 / 4 := by
      intro e k y a hc hek heg hkg je jk hy hF
      have hmem : ∀ f ∈ ({e, k, g} : Finset E), f ∈ G.edges ∧ f ∈ M := fun f hf =>
        ⟨(mem_cut.1 (hc ▸ hf)).1, hx.2 (hc ▸ hf)⟩
      have he := hmem e (by simp)
      have hk := hmem k (by simp)
      have hyv := (je.mem he.1).2
      have hxy : x ≠ y := fun h => hy (h ▸ hx)
      obtain ⟨k', g', hk'M, hcy, n1, n2, n3⟩ :=
        exists_free_arm hG hyv hy (je.symm.mem_cut_left he.1 hxy.symm) he.2
      obtain ⟨c, d, h⟩ := hG.exists_config h3v je jk j3 hc hcy hek heg hkg n1 n2 n3
      obtain ⟨ma, mb, mc, md⟩ := h.abcd_mem hl
      -- `z` cannot lie with the second shortcut
      have hzside : ∀ T ⊆ (h.suppress hl).verts,
          ((h.suppress hl).cut (h.suppress hl).edges T).card = 3 →
          (h.suppress hl).cut (h.suppress hl).edges T ⊆ M \ {e, k, k'} →
          a ∉ T → y₃ ∉ T → c ∈ T → d ∈ T → z ∉ T := by
        intro T hT hT3 hTM ha hb hc' hd hzT
        obtain ⟨l1, l2⟩ := h.lift_four_cut hl hT hT3 ha hb hc' hd
        have hxT : x ∉ T := fun h' => ((h.mem_sup_verts hl).1 (hT h')).2.1 rfl
        refine hF ⟨insert y T, ?_, l1, l2.trans (insert_subset he.2 (hTM.trans sdiff_subset)),
          mem_insert_of_mem hzT, ?_, mem_insert_self _ _, ?_, ?_⟩
        · exact insert_subset hyv fun v hv => ((h.mem_sup_verts hl).1 (hT hv)).1
        · simp [hxy, hxT]
        · simp [h.ay, ha]
        · simp [h.by, hb]
      obtain ⟨ρ, r1, r2, r3⟩ := step h he.2 (by
        refine ⟨if z ∈ (h.suppress hl).verts then z else a, by split_ifs <;> assumption, c, mc,
          fun v hv => ?_, fun S hS hS3 hSM => ?_⟩
        · have hvm := (h.mem_sup_verts hl).1 hv.1
          rcases h.uncovered_suppress hl he.2 hv with h' | h' | h'
          · rcases hz v h' with h'' | h''
            · exact absurd h'' hvm.2.1
            · left; rw [← h'', ite_eq_left hv.1]
          · exact absurd hk.2 h'.2
          · right; exact h'.1
        · rcases h.separates hl hA hS hS3 with ⟨u1, u2, u3, u4⟩ | ⟨u1, u2, u3, u4⟩
          · simp only [u3, not_false_eq_true, iff_true]
            split_ifs with hzm
            · by_contra hzS
              exact hzside ((h.suppress hl).verts \ S) sdiff_subset
                (by rw [cut_compl le_rfl, hS3]) (by rw [cut_compl le_rfl]; exact hSM)
                (by simp [u1]) (by simp [u2]) (by simp [mc, u3]) (by simp [md, u4])
                (mem_sdiff.2 ⟨hzm, hzS⟩)
            · exact u1
          · simp only [u3, not_true_eq_false, iff_false]
            split_ifs with hzm
            · exact hzside S hS.1 hS3 hSM u1 u2 u3 u4
            · exact u1)
      exact ⟨ρ, r1, r2, fun f hf f1 f2 => r3 f hf f1 f2 fun h' => hk'M (h' ▸ hf)⟩
    have hcut' : G.cut G.edges {x} = {e₂, e₁, g} := by rw [hcut]; ext; simp; tauto
    obtain ⟨ρ₁, r1, r2, r3⟩ := dir hcut h12 h1g h2g j1 j2 c1 F1
    obtain ⟨ρ₂, s1, s2, s3⟩ := dir hcut' h12.symm h2g h1g j2 j1 c2 F2
    refine (r1.mix s1 (t := 1 / 2) (by norm_num) (by norm_num)).pad (by norm_num) fun f hf => ?_
    have n1 := r1.nonneg hf
    have n2 := s1.nonneg hf
    by_cases f1 : f = e₁
    · subst f1; linarith
    by_cases f2 : f = e₂
    · subst f2; linarith
    rw [r3 f hf f1 f2, s3 f hf f2 f1]; norm_num
  · -- Case 1: every vertex is covered
    push Not at hcov
    have hee := hM he₀
    have hlf := hl e₀ hee
    have je := joins_src_tgt (G := G) e₀
    obtain ⟨hxv, hyv⟩ := je.mem hee
    obtain ⟨k, g, hkM, hc, n1, n2, n3⟩ :=
      exists_free_arm hG hxv (hcov _) (je.mem_cut_left hee hlf) he₀
    obtain ⟨k', g', hkM', hc', n1', n2', n3'⟩ :=
      exists_free_arm hG hyv (hcov _) (je.symm.mem_cut_left hee hlf.symm) he₀
    obtain ⟨a, ja, -⟩ := exists_end (G := G) (x := G.src e₀) (f := k) (by rw [hc]; simp)
    obtain ⟨b, jb, -⟩ := exists_end (G := G) (x := G.src e₀) (f := g) (by rw [hc]; simp)
    obtain ⟨c, d, h⟩ := hG.exists_config h3v je ja jb hc hc' n1 n2 n3 n1' n2' n3'
    obtain ⟨ma, mb, mc, md⟩ := h.abcd_mem hl
    obtain ⟨ρ, r1, r2, r3⟩ := step h he₀ (by
      refine ⟨a, ma, c, mc, fun v hv => ?_, fun S hS hS3 _ => ?_⟩
      · rcases h.uncovered_suppress hl he₀ hv with h' | h' | h'
        · exact absurd h' (hcov v)
        · exact Or.inl h'.1
        · exact Or.inr h'.1
      · rcases h.separates hl hA hS hS3 with ⟨u1, u2, u3, u4⟩ | ⟨u1, u2, u3, u4⟩ <;>
          simp [u1, u3])
    refine r1.pad (by norm_num) fun f hf => ?_
    by_cases f1 : f = e₀
    · subst f1; linarith
    rw [r3 f hf f1 (fun h' => hkM (h' ▸ hf)) (fun h' => hkM' (h' ▸ hf))]

/-- **Theorem A (atom theorem).** Every cubic atom with at most two uncovered vertices has a law on
spanning 2-edge-connected subgraphs that keeps every free label and omits every paid label with
probability exactly `1/4`. -/
theorem atom_law (hG : G.CubicAtom) (h2 : 2 ≤ G.verts.card) (hM : M ⊆ G.edges)
    (hU : (G.verts.filter fun v => G.cut G.edges {v} ⊆ M).card ≤ 2) :
    HasLaw G M fun _ => 1 / 4 := by
  refine balanced_law _ G M rfl h2 hG.toCubic3 hM ?_
  set A := G.verts.filter fun v => G.cut G.edges {v} ⊆ M with hA
  have hAv : ∀ v, G.Uncovered M v ↔ v ∈ A := fun v => by simp [hA, Uncovered]
  obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ G.verts, ∃ q ∈ G.verts, ∀ v ∈ A, v = p ∨ v = q := by
    obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < G.verts.card)
    have hsub : A ⊆ G.verts := filter_subset _ _
    rcases A.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · exact ⟨w, hw, w, hw, by simp [h0]⟩
    rcases (A.erase p).eq_empty_or_nonempty with h1 | ⟨q, hq⟩
    · refine ⟨p, hsub hp, p, hsub hp, fun v hv => ?_⟩
      by_contra hcon
      have : v ∈ A.erase p := mem_erase.2 ⟨by tauto, hv⟩
      simp [h1] at this
    · refine ⟨p, hsub hp, q, hsub (mem_of_mem_erase hq), fun v hv => ?_⟩
      by_contra hcon
      push Not at hcon
      have : ({p, q, v} : Finset V) ⊆ A := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        exacts [hp, mem_of_mem_erase hq, hv]
      have h3 : ({p, q, v} : Finset V).card = 3 :=
        card_eq_three.2 ⟨p, q, v, (ne_of_mem_erase hq).symm, hcon.1.symm, hcon.2.symm, rfl⟩
      have := card_le_card this
      omega
  exact ⟨p, hp, q, hq, fun v hv => hpq v ((hAv v).1 hv), fun S hS h3 => absurd h3 (hG.atom S hS)⟩

end CrownJewels
