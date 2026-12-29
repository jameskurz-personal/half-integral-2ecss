module

public import CrownJewels.Exclusion
public import CrownJewels.Price

/-!
# The weighted atom theorem at rate 22/85

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

Write `q = 22/85`, `k = 1/q - 1 = 63/22` and `β = k - 3 + 1/k = 295/1386`. `weighted_atom` is
Theorem 1: a cubic atom with at most two uncovered vertices and nonnegative prices `w` of total `W`
has a valid deletion that saves at least `q (W + B)`, where
* `B = (k - 2) max w` if every vertex is covered and the order is at least four,
* `B = β max w` over the edges at `x` if `x` is the only uncovered vertex,
* `B = 0` if there are two uncovered vertices, and `B = β max w` on the covered triple edge.

The induction runs over all cubic 3-edge-connected multigraphs. `rate_balanced` is the statement
without bonus, for balanced partitions. `rate_bonus` is the statement with bonus `β w j`, for
partitions with at most one uncovered vertex and no all-paid essential 3-edge cut.
-/

@[expose] public section

namespace CrownJewels

open Finset Multigraph

/-- The omission rate `q = 22/85`. -/
def qRate : ℚ := 22 / 85

/-- `k = 1/q - 1`. -/
def kGain : ℚ := 63 / 22

/-- `β = k - 3 + 1/k`. -/
def βGain : ℚ := 295 / 1386

theorem constants : kGain = 1 / qRate - 1 ∧ βGain = kGain - 3 + 1 / kGain := by
  norm_num [qRate, kGain, βGain]

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {M : Finset E}

/-- The paid labels after suppressing `e`. The shortcuts `g, g'` stay paid only if they cost more
than `e`. -/
def newPaid (M : Finset E) (w : E → ℚ) (e k g k' g' : E) : Finset E :=
  (M \ {e, k, k'}).filter fun f => (f = g ∨ f = g') → w e < w f

/-- The prices after suppressing `e`. -/
def newPrice (w : E → ℚ) (e g g' : E) (f : E) : ℚ := if f = g ∨ f = g' then w f - w e else w f

/-- The price lost at a kept arm. -/
def fullLoss (M : Finset E) (w : E → ℚ) (f : E) : ℚ := if f ∈ M then w f else 0

/-- The price lost at an arm that becomes a shortcut. -/
def shortLoss (M : Finset E) (w : E → ℚ) (e f : E) : ℚ := if f ∈ M then min (w f) (w e) else 0

theorem shortLoss_le (w : E → ℚ) {e f : E} (he : 0 ≤ w e) : shortLoss M w e f ≤ w e := by
  unfold shortLoss; split_ifs
  exacts [min_le_right _ _, he]

theorem shortLoss_le' (w : E → ℚ) {e f : E} (hf : f ∈ M) : shortLoss M w e f ≤ w f := by
  unfold shortLoss; rw [ite_eq_left hf]; exact min_le_left _ _

theorem newPaid_subset {w : E → ℚ} {e k g k' g' : E} :
    newPaid M w e k g k' g' ⊆ M \ {e, k, k'} := filter_subset _ _

namespace Multigraph.Config

variable {x y a b c d : V} {e k g k' g' : E}

/-- Price accounting for one suppression. -/
theorem total (h : G.Config x y a b c d e k g k' g') {w : E → ℚ} (he : e ∈ M)
    (hw : ∀ f ∈ M, 0 ≤ w f) :
    ∑ f ∈ M, w f ≤ ∑ f ∈ newPaid M w e k g k' g', newPrice w e g g' f + w e + fullLoss M w k +
      fullLoss M w k' + shortLoss M w e g + shortLoss M w e g' := by
  have hsub : newPaid M w e k g k' g' ⊆ M := newPaid_subset.trans sdiff_subset
  have hpt : ∀ f ∈ M, w f ≤
      (if f ∈ newPaid M w e k g k' g' then newPrice w e g g' f else 0) + (if f = e then w e else 0) +
      (if f = k then w k else 0) + (if f = k' then w k' else 0) +
      (if f = g then min (w g) (w e) else 0) + (if f = g' then min (w g') (w e) else 0) := by
    intro f hf
    have := hw f hf
    by_cases i1 : f = e
    · subst i1; simp [newPaid, h.ek, h.eg, h.ek', h.eg']
    by_cases i2 : f = k
    · subst i2; simp [newPaid, h.ek.symm, h.kg, h.kk, h.kg1]
    by_cases i3 : f = k'
    · subst i3; simp [newPaid, h.ek'.symm, h.kk.symm, h.gk.symm, h.kg']
    by_cases i4 : f = g
    · subst i4
      by_cases hlt : w e < w f
      · simp [newPaid, newPrice, hf, i1, i2, i3, h.gg, hlt, min_eq_right hlt.le]
      · simp [newPaid, i1, i2, i3, h.gg, hlt, min_eq_left (not_lt.1 hlt)]
    by_cases i5 : f = g'
    · subst i5
      by_cases hlt : w e < w f
      · simp [newPaid, newPrice, hf, i1, i2, i3, h.gg.symm, hlt, min_eq_right hlt.le]
      · simp [newPaid, i1, i2, i3, h.gg.symm, hlt, min_eq_left (not_lt.1 hlt)]
    · simp [newPaid, newPrice, hf, i1, i2, i3, i4, i5]
  refine (sum_le_sum hpt).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_ite_eq', sum_ite_mem, inter_eq_right.2 hsub, he, ite_true,
    fullLoss, shortLoss]

/-- **Lifting a deletion.** The saving grows by at least the price of `e`. -/
theorem lift_price (h : G.Config x y a b c d e k g k' g') (hl : G.Loopless) (hM : M ⊆ G.edges)
    {w : E → ℚ} (he : e ∈ M) (h0 : 0 ≤ w e) {N : Finset E} (hN : N ⊆ M \ {e, k, k'}) {s : ℚ}
    (hs : Saves (h.suppress hl) N (newPrice w e g g') s) : Saves G M w (s + w e) := by
  obtain ⟨D', d1, d2, d3⟩ := hs
  have hD'M : D' ⊆ M := (d1.trans hN).trans sdiff_subset
  have heD' : e ∉ D' := fun h' => by have := hN (d1 h'); simp at this
  have hsum : ∑ f ∈ D', w f = ∑ f ∈ D', newPrice w e g g' f + (if g ∈ D' then w e else 0) +
      (if g' ∈ D' then w e else 0) := by
    rw [← sum_ite_eq' D' g fun _ => w e, ← sum_ite_eq' D' g' fun _ => w e, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    unfold newPrice
    by_cases i4 : f = g
    · subst i4; simp [h.gg]
    · by_cases i5 : f = g'
      · subst i5; simp [h.gg.symm]
      · simp [i4, i5]
  refine ⟨if g ∉ D' ∧ g' ∉ D' then insert e D' else D', ?_, h.lift_cutTwo hl (fun f hf => ?_) d2, ?_⟩
  · split_ifs
    exacts [insert_subset he hD'M, hD'M]
  · have := hN (d1 hf)
    rw [mem_sdiff] at this
    exact mem_sdiff.2 ⟨hM this.1, this.2⟩
  · by_cases q1 : g ∈ D' <;> by_cases q2 : g' ∈ D' <;>
      simp only [q1, q2, ite_true, ite_false, not_true_eq_false, not_false_eq_true, and_false,
        and_true, sum_insert heD'] at hsum ⊢ <;> linarith

theorem newPrice_nonneg {w : E → ℚ} (hw : ∀ f ∈ M, 0 ≤ w f) {f : E}
    (hf : f ∈ newPaid M w e k g k' g') : 0 ≤ newPrice w e g g' f := by
  have h1 := mem_filter.1 hf
  unfold newPrice
  split_ifs with h2
  · linarith [h1.2 h2]
  · exact hw f (mem_sdiff.1 h1.1).1

/-- One suppression in units of prices. The labels of `X` are fixed present in advance. -/
theorem step (h : G.Config x y a b c d e k g k' g') (hl : G.Loopless) (hM : M ⊆ G.edges)
    {w : E → ℚ} (hw : ∀ f ∈ M, 0 ≤ w f) (he : e ∈ M) (X : Finset E) {t : ℚ}
    (hs : Saves (h.suppress hl) (newPaid M w e k g k' g' \ X) (newPrice w e g g')
      (qRate * ∑ f ∈ newPaid M w e k g k' g' \ X, newPrice w e g g' f + t)) :
    Saves G M w (qRate * (∑ f ∈ M, w f - w e - fullLoss M w k - fullLoss M w k' -
      shortLoss M w e g - shortLoss M w e g' - ∑ f ∈ M ∩ X, w f) + w e + t) := by
  refine (h.lift_price hl hM he (hw e he) (sdiff_subset.trans newPaid_subset) hs).mono ?_
  have h1 := h.total he hw
  have h2 : ∑ f ∈ newPaid M w e k g k' g', newPrice w e g g' f ≤
      ∑ f ∈ newPaid M w e k g k' g' \ X, newPrice w e g g' f + ∑ f ∈ M ∩ X, w f := by
    rw [← sum_sdiff (s₁ := newPaid M w e k g k' g' ∩ X) (s₂ := newPaid M w e k g k' g')
      inter_subset_left, sdiff_inter_self_left]
    refine add_le_add_right ?_ _
    refine (sum_le_sum fun f hf => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (inter_subset_inter (newPaid_subset.trans sdiff_subset) le_rfl) fun f hf _ =>
        hw f (mem_inter.1 hf).1)
    unfold newPrice
    split_ifs
    · linarith [hw e he]
    · exact le_rfl
  have hq : (0 : ℚ) ≤ qRate := by norm_num [qRate]
  have := mul_le_mul_of_nonneg_left (h1.trans (by linarith :
    _ ≤ ∑ f ∈ newPaid M w e k g k' g' \ X, newPrice w e g g' f + ∑ f ∈ M ∩ X, w f + w e +
      fullLoss M w k + fullLoss M w k' + shortLoss M w e g + shortLoss M w e g')) hq
  linarith

/-- An old edge at an old vertex is still there after the suppression. -/
theorem cut_single_mem (h : G.Config x y a b c d e k g k' g') (hl : G.Loopless) {v : V} {f : E}
    (hv : v ∈ (h.suppress hl).verts) (hf : f ∈ G.cut G.edges {v}) (i1 : f ≠ e) (i2 : f ≠ k)
    (i4 : f ≠ k') : f ∈ (h.suppress hl).cut (h.suppress hl).edges {v} := by
  rw [h.mem_sup_verts] at hv
  rw [mem_cut] at hf
  have hend : ∀ {f u w}, G.Joins f u w → G.Crosses {v} f → u ≠ v → w = v := by
    intro f u w hj hcr hu
    have := (hj.crosses _).1 hcr
    simp only [mem_singleton, hu, false_iff, not_not] at this
    exact this
  rw [mem_cut]
  refine ⟨by simp [Config.suppress, hf.1, i1, i2, i4], ?_⟩
  by_cases i3 : f = g
  · subst i3
    have := hend h.hg hf.2 hv.2.1.symm
    simp [Crosses, Config.suppress, this.symm, h.ab]
  by_cases i5 : f = g'
  · subst i5
    have := hend h.hg' hf.2 hv.2.2.symm
    simp [Crosses, Config.suppress, h.gg.symm, this.symm, h.cd]
  · have := hf.2
    simpa only [Crosses, Config.suppress, i3, i5, ite_false] using this

/-- The shortcut `g` ends at `a`. -/
theorem short_mem (h : G.Config x y a b c d e k g k' g') (hl : G.Loopless) :
    g ∈ (h.suppress hl).cut (h.suppress hl).edges {a} := by
  rw [mem_cut]
  refine ⟨by simp [Config.suppress, h.mem.2.2.1, h.eg.symm, h.kg.symm, h.gk], ?_⟩
  simp [Crosses, Config.suppress, h.ab.symm]

/-- The uncovered vertices after a suppression, for any set of paid labels that is small enough. -/
theorem uncovered_new (h : G.Config x y a b c d e k g k' g') (hl : G.Loopless) (he : e ∈ M)
    {N : Finset E} (hN : N ⊆ M \ {e, k, k'}) {v : V} (hv : (h.suppress hl).Uncovered N v) :
    G.Uncovered M v ∨ (v = a ∧ k ∉ M) ∨ (v = c ∧ k' ∉ M) :=
  h.uncovered_suppress hl he ⟨hv.1, hv.2.trans hN⟩

/-- **Balance after a suppression.** If the direction `x → y` is not forbidden and only `z` and the
far end `c` of the kept arm at `y` may be uncovered, the smaller graph is balanced. -/
theorem balanced_new (h : G.Config x y a b c d e k g k' g') (hG : G.CubicAtom) (he : e ∈ M) {z : V}
    (hF : ¬ G.Forbidden M x z y a b) {N : Finset E} (hN : N ⊆ M \ {e, k, k'})
    (hu : ∀ v, (h.suppress hG.loopless).Uncovered N v → v = z ∨ v = c) :
    (h.suppress hG.loopless).Balanced N := by
  have hl := hG.loopless
  obtain ⟨ma, mb, mc, md⟩ := h.abcd_mem hl
  have hzside : ∀ T ⊆ (h.suppress hl).verts,
      ((h.suppress hl).cut (h.suppress hl).edges T).card = 3 →
      (h.suppress hl).cut (h.suppress hl).edges T ⊆ N →
      a ∉ T → b ∉ T → c ∈ T → d ∈ T → z ∉ T := by
    intro T hT hT3 hTM ha hb hc' hd hzT
    obtain ⟨l1, l2⟩ := h.lift_four_cut hl hT hT3 ha hb hc' hd
    have hxT : x ∉ T := fun h' => ((h.mem_sup_verts hl).1 (hT h')).2.1 rfl
    refine hF ⟨insert y T, ?_, l1, l2.trans (insert_subset he ((hTM.trans hN).trans sdiff_subset)),
      mem_insert_of_mem hzT, ?_, mem_insert_self _ _, ?_, ?_⟩
    · exact insert_subset h.mem_verts.2.1 fun v hv => ((h.mem_sup_verts hl).1 (hT hv)).1
    · simp [h.xy, hxT]
    · simp [h.ay, ha]
    · simp [h.by, hb]
  refine ⟨if z ∈ (h.suppress hl).verts then z else a, by split_ifs <;> assumption, c, mc,
    fun v hv => ?_, fun S hS hS3 hSM => ?_⟩
  · rcases hu v hv with h' | h'
    · left; rw [← h', ite_eq_left hv.1]
    · right; exact h'
  · rcases h.separates hl hG hS hS3 with ⟨u1, u2, u3, u4⟩ | ⟨u1, u2, u3, u4⟩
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
      · exact u1

/-- The configuration at the second center `f = yv`. -/
theorem second {w v : V} {r f k₂ g₂ : E} (h : G.Config x y a b w v e k g r f) (hG : G.Cubic3)
    (hn : 3 ≤ G.verts.card) (hv : G.cut G.edges {v} = {f, k₂, g₂}) (h1 : f ≠ k₂) (h2 : f ≠ g₂)
    (h3 : k₂ ≠ g₂) : ∃ c₂ d₂, G.Config y v x w c₂ d₂ f e r k₂ g₂ :=
  hG.exists_config hn h.hg' h.he.symm h.hk' (by rw [h.hy]; ext; simp; tauto) hv h.eg'.symm
    h.kg'.symm h.ek' h1 h2 h3

end Multigraph.Config

/-- No essential 3-edge cut is all-paid. -/
def NoPaidCut (G : Multigraph V E) (M : Finset E) : Prop :=
  ∀ S, G.Essential S → (G.cut G.edges S).card = 3 → ¬ G.cut G.edges S ⊆ M

/-- At most one vertex is uncovered, and the label `j` ends there. -/
def BonusAt (G : Multigraph V E) (M : Finset E) (j : E) : Prop :=
  ∃ x, ∀ v, G.Uncovered M v → v = x ∧ j ∈ G.cut G.edges {v}

/-- The rate `q`, raised to `q (1 + β)` at the label `j`. -/
def bonusRate (j : E) (e : E) : ℚ := if e = j then qRate * (1 + βGain) else qRate

/-- The statement without bonus for all smaller graphs. -/
def RateBelow (V E : Type*) [DecidableEq V] [DecidableEq E] (n : ℕ) : Prop :=
  ∀ (G : Multigraph V E) (M : Finset E), G.verts.card < n → 2 ≤ G.verts.card → G.Cubic3 →
    M ⊆ G.edges → G.Balanced M → HasRate G M fun _ => qRate

/-- The statement with bonus for all smaller graphs. -/
def BonusBelow (V E : Type*) [DecidableEq V] [DecidableEq E] (n : ℕ) : Prop :=
  ∀ (G : Multigraph V E) (M : Finset E) (j : E), G.verts.card < n → 2 ≤ G.verts.card → G.Cubic3 →
    M ⊆ G.edges → NoPaidCut G M → j ∈ M → BonusAt G M j → HasRate G M (bonusRate j)

theorem bonus_sum {j : E} (hj : j ∈ M) (w : E → ℚ) :
    ∑ e ∈ M, bonusRate j e * w e = qRate * ∑ e ∈ M, w e + qRate * βGain * w j := by
  have : ∀ e ∈ M, bonusRate j e * w e =
      qRate * w e + if e = j then qRate * βGain * w j else 0 := by
    intro e _
    unfold bonusRate
    split_ifs with h
    · subst h; ring
    · ring
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq', ite_eq_left hj, mul_sum]

section Atom

variable {x y z a b c d v w' : V} {e k g k' g' r f : E} {w : E → ℚ}

/-- One suppression with the inductive statement without bonus. -/
theorem Multigraph.Config.step_rate (h : G.Config x y a b c d e k g k' g') (hG : G.CubicAtom)
    (ih : RateBelow V E G.verts.card) (hM : M ⊆ G.edges) (hw : ∀ f ∈ M, 0 ≤ w f) (he : e ∈ M)
    (X : Finset E)
    (hbal : (h.suppress hG.loopless).Balanced (newPaid M w e k g k' g' \ X)) :
    Saves G M w (qRate * (∑ f ∈ M, w f - w e - fullLoss M w k - fullLoss M w k' -
      shortLoss M w e g - shortLoss M w e g' - ∑ f ∈ M ∩ X, w f) + w e) := by
  have hl := hG.loopless
  have hc := h.card_verts hl
  obtain ⟨ma, mb, -, -⟩ := h.abcd_mem hl
  have h2 : 2 ≤ (h.suppress hl).verts.card := one_lt_card.2 ⟨a, ma, b, mb, h.ab⟩
  have hs := ih _ (newPaid M w e k g k' g' \ X) (by omega) h2 (h.suppress_cubic3 hl hG)
    ((sdiff_subset.trans newPaid_subset).trans (sdiff_subset_sdiff hM le_rfl)) hbal
    (newPrice w e g g') fun f hf => Config.newPrice_nonneg hw (mem_sdiff.1 hf).1
  rw [← mul_sum] at hs
  have := h.step hl hM hw he X (t := 0) (by simpa using hs)
  simpa using this

/-- **No uncovered vertex.** Suppressing a dearest edge gains `(k - 2) max w`. -/
theorem covered_gain (hG : G.CubicAtom) (hn : 3 ≤ G.verts.card) (ih : RateBelow V E G.verts.card)
    (hM : M ⊆ G.edges) (hw : ∀ f ∈ M, 0 ≤ w f) (hcov : ∀ v, ¬ G.Uncovered M v) (he : e ∈ M)
    (hmax : ∀ f ∈ M, w f ≤ w e) :
    Saves G M w (qRate * (∑ f ∈ M, w f + (kGain - 2) * w e)) := by
  have hee := hM he
  have hl := hG.loopless
  have hlf := hl e hee
  have je := joins_src_tgt (G := G) e
  obtain ⟨hxv, hyv⟩ := je.mem hee
  obtain ⟨k, g, hkM, hc, n1, n2, n3⟩ :=
    exists_free_arm hG.toCubic3 hxv (hcov _) (je.mem_cut_left hee hlf) he
  obtain ⟨k', g', hkM', hc', n1', n2', n3'⟩ :=
    exists_free_arm hG.toCubic3 hyv (hcov _) (je.symm.mem_cut_left hee hlf.symm) he
  obtain ⟨a, ja, -⟩ := exists_end (G := G) (x := G.src e) (f := k) (by rw [hc]; simp)
  obtain ⟨b, jb, -⟩ := exists_end (G := G) (x := G.src e) (f := g) (by rw [hc]; simp)
  obtain ⟨c, d, h⟩ := hG.exists_config hn je ja jb hc hc' n1 n2 n3 n1' n2' n3'
  have hN : newPaid M w e k g k' g' \ ∅ ⊆ M \ {e, k, k'} := sdiff_subset.trans newPaid_subset
  have hgN : g ∉ newPaid M w e k g k' g' \ ∅ := fun h' => by
    have h1 := mem_filter.1 (mem_sdiff.1 h').1
    exact absurd (h1.2 (Or.inl rfl)) (not_lt.2 (hmax g (mem_sdiff.1 h1.1).1))
  have hF : ¬ G.Forbidden M (G.src e) (G.src e) (G.tgt e) a b := by
    rintro ⟨T, -, -, -, t1, t2, -⟩; exact t2 t1
  refine (h.step_rate hG ih hM hw he ∅ (h.balanced_new hG he hF hN fun v hv => ?_)).mono ?_
  · rcases h.uncovered_new hl he hN hv with h' | h' | h'
    · exact absurd h' (hcov v)
    · exact absurd (hv.2 (h'.1 ▸ h.short_mem hl)) hgN
    · exact Or.inr h'.1
  · have h0 := hw e he
    have l1 := shortLoss_le (M := M) w (e := e) (f := g) h0
    have l2 := shortLoss_le (M := M) w (e := e) (f := g') h0
    simp only [fullLoss, hkM, hkM', ite_false, inter_empty, sum_empty, qRate, kGain]
    linarith

/-- **The second choice is not blocked.** The better of the two centers `e` and `f` gains `β w e`. -/
theorem unblocked_gain (hG : G.CubicAtom) (hn : 3 ≤ G.verts.card)
    (ih : RateBelow V E G.verts.card) (hM : M ⊆ G.edges) (hw : ∀ f ∈ M, 0 ≤ w f)
    (h : G.Config x y a b w' v e k g r f) (hx : G.Uncovered M x)
    (hz : ∀ u, G.Uncovered M u → u = x ∨ u = z) (hr : r ∉ M) (hF : ¬ G.Forbidden M x z y a b)
    (hk : w k ≤ w e) (hun : f ∈ M → ¬ G.Blocked M y z v x w') :
    Saves G M w (qRate * (∑ f ∈ M, w f + βGain * w e)) := by
  have hl := hG.loopless
  have hxM : ∀ i ∈ ({e, k, g} : Finset E), i ∈ M := fun i hi => hx.2 (h.hx ▸ hi)
  have he := hxM e (by simp)
  have hkM := hxM k (by simp)
  have h0 := hw e he
  -- first center `e`
  have op1 : Saves G M w (qRate * (∑ f ∈ M, w f - w e - fullLoss M w k - fullLoss M w r -
      shortLoss M w e g - shortLoss M w e f - ∑ f ∈ M ∩ ∅, w f) + w e) := by
    refine h.step_rate hG ih hM hw he ∅ (h.balanced_new hG he hF
      (sdiff_subset.trans newPaid_subset) fun u hu => ?_)
    have hum := (h.mem_sup_verts hl).1 hu.1
    rcases h.uncovered_new hl he (sdiff_subset.trans newPaid_subset) hu with h' | h' | h'
    · exact Or.inl ((hz u h').resolve_left hum.2.1)
    · exact absurd hkM h'.2
    · exact Or.inr h'.1
  have l1 := shortLoss_le (M := M) w (e := e) (f := g) h0
  simp only [fullLoss, hkM, hr, ite_true, ite_false, inter_empty, sum_empty] at op1
  by_cases hf : f ∈ M
  swap
  · refine op1.mono ?_
    simp only [shortLoss, hf, ite_false]
    unfold shortLoss at l1
    simp only [qRate, βGain]
    linarith
  -- second center `f`
  have hnb := hun hf
  have hvz : v ≠ z := fun h' => hnb (Or.inl h')
  have hF2 : ¬ G.Forbidden M y z v x w' := fun h' => hnb (Or.inr h')
  have hvc : ¬ G.Uncovered M v := fun h' => (hz v h').elim h.dx hvz
  have hfE := hM hf
  obtain ⟨k₂, g₂, hk₂, hcv, n1, n2, n3⟩ := exists_free_arm hG.toCubic3 (h.hg'.mem hfE).2 hvc
    (h.hg'.symm.mem_cut_left hfE h.dy) hf
  obtain ⟨c₂, d₂, h₂⟩ := h.second hG.toCubic3 hn hcv n1 n2 n3
  have op2 : Saves G M w (qRate * (∑ f ∈ M, w f - w f - fullLoss M w e - fullLoss M w k₂ -
      shortLoss M w f r - shortLoss M w f g₂ - ∑ f ∈ M ∩ ∅, w f) + w f) := by
    refine h₂.step_rate hG ih hM hw hf ∅ (h₂.balanced_new hG hf hF2
      (sdiff_subset.trans newPaid_subset) fun u hu => ?_)
    rcases h₂.uncovered_new hl hf (sdiff_subset.trans newPaid_subset) hu with h' | h' | h'
    · rcases hz u h' with rfl | h''
      · exact absurd ((mem_sdiff.1 (newPaid_subset (mem_sdiff.1 (hu.2 (h₂.short_mem hl))).1)).1) hr
      · exact Or.inl h''
    · exact absurd he h'.2
    · exact Or.inr h'.1
  have hf0 := hw f hf
  have l2 := shortLoss_le (M := M) w (e := f) (f := g₂) hf0
  have l3 := shortLoss_le' (M := M) w (e := e) hf
  have l4 : shortLoss M w f r = 0 := by simp [shortLoss, hr]
  simp only [fullLoss, he, hk₂, l4, ite_true, ite_false, inter_empty, sum_empty] at op2
  rcases le_total (kGain * w f) ((kGain - 1) * w e) with ht | ht
  · refine op1.mono ?_
    simp only [qRate, βGain, kGain] at ht ⊢
    linarith
  · refine op2.mono ?_
    simp only [qRate, βGain, kGain] at ht ⊢
    linarith

/-- **The second choice is blocked, center `e`.** By the exclusion lemma only `z` may be uncovered,
so the smaller graph has a bonus at an untouched edge of `z`. -/
theorem blocked_first (hG : G.CubicAtom) (ih : BonusBelow V E G.verts.card) (hM : M ⊆ G.edges)
    (hw : ∀ f ∈ M, 0 ≤ w f) (h : G.Config x y a b w' v e k g r f) (hx : G.Uncovered M x)
    (hzU : G.Uncovered M z) (hxz : z ≠ x) (hz : ∀ u, G.Uncovered M u → u = x ∨ u = z) (hr : r ∉ M)
    (hf : f ∈ M) (hF : ¬ G.Forbidden M x z y a b) (hbl : G.Blocked M y z v x w')
    (hk : w k ≤ w e) {β : ℚ} (hβ : ∀ j ∈ G.cut G.edges {z}, j ≠ f → β ≤ w j) :
    Saves G M w (qRate * (∑ f ∈ M, w f + (kGain - 2) * w e - w f + βGain * β)) := by
  have hl := hG.loopless
  have hxM : ∀ i ∈ ({e, k, g} : Finset E), i ∈ M := fun i hi => hx.2 (h.hx ▸ hi)
  have he := hxM e (by simp)
  have hkM := hxM k (by simp)
  have h0 := hw e he
  have hyz : z ≠ y := by
    rintro rfl; exact hr (hzU.2 (by rw [h.hy]; simp))
  -- an edge at `z` that touches neither `x` nor `y`
  have ends : ∀ {i u u'}, G.Joins i u u' → i ∈ G.cut G.edges {z} → z = u ∨ z = u' := by
    intro i u u' hj hi
    have := (hj.crosses _).1 (mem_cut.1 hi).2
    simp only [mem_singleton] at this
    by_contra hcon
    push Not at hcon
    exact this ⟨fun h' => absurd h'.symm hcon.1, fun h' => absurd h'.symm hcon.2⟩
  have hez : e ∉ G.cut G.edges {z} := fun h' => (ends h.he h').elim hxz hyz
  have hkg : k ∈ G.cut G.edges {z} → g ∉ G.cut G.edges {z} := fun h1 h2 =>
    h.ab (((ends h.hk h1).resolve_left hxz).symm.trans ((ends h.hg h2).resolve_left hxz))
  obtain ⟨j, hj, je, jk, jg, jf⟩ : ∃ j ∈ G.cut G.edges {z}, j ≠ e ∧ j ≠ k ∧ j ≠ g ∧ j ≠ f := by
    by_contra hcon
    push Not at hcon
    have h3 := hG.cubic z hzU.1
    have hall : ∃ i, G.cut G.edges {z} ⊆ {i, f} := by
      by_cases hkz : k ∈ G.cut G.edges {z}
      · refine ⟨k, fun i hi => ?_⟩
        by_cases ik : i = k
        · simp [ik]
        · simp [hcon i hi (fun h' => hez (h' ▸ hi)) ik fun h' => hkg hkz (h' ▸ hi)]
      · refine ⟨g, fun i hi => ?_⟩
        by_cases ig : i = g
        · simp [ig]
        · simp [hcon i hi (fun h' => hez (h' ▸ hi)) (fun h' => hkz (h' ▸ hi)) ig]
    obtain ⟨i, hi⟩ := hall
    have := (card_le_card hi).trans card_le_two
    omega
  have hjM := hzU.2 hj
  have jr : j ≠ r := fun h' => hr (h' ▸ hjM)
  have h' := h.swapR
  have hc := h'.card_verts hl
  obtain ⟨ma, mb, -, -⟩ := h'.abcd_mem hl
  have h2 : 2 ≤ (h'.suppress hl).verts.card := one_lt_card.2 ⟨a, ma, b, mb, h.ab⟩
  have hjN : j ∈ newPaid M w e k g f r :=
    mem_filter.2 ⟨by simp [hjM, je, jk, jf], fun h'' => by tauto⟩
  have hs := ih _ (newPaid M w e k g f r) j (by omega) h2 (h'.suppress_cubic3 hl hG)
    (newPaid_subset.trans (sdiff_subset_sdiff hM le_rfl))
    (fun S hS hS3 hSM => exclusion_swap hG h hx hz hF hbl hS hS3
      (hSM.trans (newPaid_subset.trans sdiff_subset))) hjN
    ⟨z, fun u hu => by
      have hum := (h'.mem_sup_verts hl).1 hu.1
      have huz : u = z := by
        rcases h'.uncovered_new hl he newPaid_subset hu with h'' | h'' | h''
        · exact (hz u h'').resolve_left hum.2.1
        · exact absurd hkM h''.2
        · exact absurd hf h''.2
      subst huz
      exact ⟨rfl, h'.cut_single_mem hl hu.1 hj je jk jf⟩⟩
    (newPrice w e g r) fun f hf => Config.newPrice_nonneg hw hf
  rw [bonus_sum hjN] at hs
  have hs' := h'.step hl hM hw he ∅ (by simpa using hs)
  have hpj : newPrice w e g r j = w j := by simp [newPrice, jg, jr]
  have l1 := shortLoss_le (M := M) w (e := e) (f := g) h0
  have l4 : shortLoss M w e r = 0 := by simp [shortLoss, hr]
  simp only [fullLoss, hkM, hf, l4, hpj, ite_true, inter_empty, sum_empty] at hs'
  refine hs'.mono ?_
  have := hβ j hj jf
  simp only [qRate, βGain, kGain]
  linarith

/-- **The second choice is blocked, center `f`.** Covering `z` in advance, or consuming it when
`v = z`, costs at most the cheapest remaining price `β` at `z`. -/
theorem blocked_second (hG : G.CubicAtom) (hn : 3 ≤ G.verts.card) (ih : RateBelow V E G.verts.card)
    (hM : M ⊆ G.edges) (hw : ∀ f ∈ M, 0 ≤ w f) (h : G.Config x y a b w' v e k g r f)
    (hx : G.Uncovered M x) (hzU : G.Uncovered M z) (hxz : z ≠ x)
    (hz : ∀ u, G.Uncovered M u → u = x ∨ u = z) (hr : r ∉ M) (hf : f ∈ M) :
    ∃ i ∈ G.cut G.edges {z}, i ≠ f ∧ (∀ j ∈ G.cut G.edges {z}, j ≠ f → w i ≤ w j) ∧
      Saves G M w (qRate * (∑ f ∈ M, w f + (kGain - 1) * w f - w e - w i)) := by
  have hl := hG.loopless
  have he : e ∈ M := hx.2 (by rw [h.hx]; simp)
  have hf0 := hw f hf
  have hfE := hM hf
  have hyz : z ≠ y := by
    rintro rfl; exact hr (hzU.2 (by rw [h.hy]; simp))
  have hF : ∀ {p q s}, ¬ G.Forbidden M y y p q s := by
    rintro p q s ⟨T, -, -, -, t1, t2, -⟩; exact t2 t1
  have l4 : shortLoss M w f r = 0 := by simp [shortLoss, hr]
  by_cases hvz : v = z
  · -- `f` ends at `z`
    subst hvz
    have hfz : f ∈ G.cut G.edges {v} := h.hg'.symm.mem_cut_left hfE h.dy
    -- name the other two edges at `z` by price
    obtain ⟨k₂, g₂, hcv, n1, n2, n3, hle⟩ : ∃ k₂ g₂, G.cut G.edges {v} = {f, k₂, g₂} ∧ f ≠ k₂ ∧
        f ≠ g₂ ∧ k₂ ≠ g₂ ∧ w k₂ ≤ w g₂ := by
      obtain ⟨i, hi, hif⟩ := exists_mem_ne (s := G.cut G.edges {v})
        (by rw [hG.cubic v hzU.1]; norm_num) f
      obtain ⟨i', h1, h2, h3⟩ := exists_third (hG.cubic v hzU.1) hfz hi hif.symm
      rcases le_total (w i) (w i') with hle | hle
      · exact ⟨i, i', h1, hif.symm, h2, h3, hle⟩
      · exact ⟨i', i, by rw [h1]; ext; simp; tauto, h2, hif.symm, h3.symm, hle⟩
    have hvM : ∀ i ∈ ({f, k₂, g₂} : Finset E), i ∈ M := fun i hi => hzU.2 (hcv ▸ hi)
    have hk₂ := hvM k₂ (by simp)
    obtain ⟨c₂, d₂, h₂⟩ := h.second hG.toCubic3 hn hcv n1 n2 n3
    refine ⟨k₂, by rw [hcv]; simp, n1.symm, fun j hj hjf => ?_, ?_⟩
    · rw [hcv, mem_insert, mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      exacts [absurd rfl hjf, le_rfl, hle]
    · have op := h₂.step_rate hG ih hM hw hf ∅ (h₂.balanced_new hG hf (z := y) hF
        (sdiff_subset.trans newPaid_subset) fun u hu => by
          have hum := (h₂.mem_sup_verts hl).1 hu.1
          rcases h₂.uncovered_new hl hf (sdiff_subset.trans newPaid_subset) hu with h' | h' | h'
          · rcases hz u h' with rfl | h''
            · exact absurd ((mem_sdiff.1 (newPaid_subset
                (mem_sdiff.1 (hu.2 (h₂.short_mem hl))).1)).1) hr
            · exact absurd h'' hum.2.2
          · exact absurd he h'.2
          · exact absurd hk₂ h'.2)
      have l2 := shortLoss_le (M := M) w (e := f) (f := g₂) hf0
      simp only [fullLoss, he, hk₂, l4, ite_true, inter_empty, sum_empty] at op
      refine op.mono ?_
      simp only [qRate, kGain]
      linarith
  · -- `z` is covered by fixing its cheapest edge `i`
    obtain ⟨i, hi, hmin⟩ := exists_min_image (G.cut G.edges {z}) w
      (card_pos.1 (by rw [hG.cubic z hzU.1]; norm_num))
    have hiM := hzU.2 hi
    have ends : ∀ {i u u'}, G.Joins i u u' → i ∈ G.cut G.edges {z} → z = u ∨ z = u' := by
      intro i u u' hj hi
      have := (hj.crosses _).1 (mem_cut.1 hi).2
      simp only [mem_singleton] at this
      by_contra hcon
      push Not at hcon
      exact this ⟨fun h' => absurd h'.symm hcon.1, fun h' => absurd h'.symm hcon.2⟩
    have hif : i ≠ f := by
      rintro rfl; exact (ends h.hg' hi).elim hyz (Ne.symm hvz)
    have hie : i ≠ e := by
      rintro rfl; exact (ends h.he hi).elim hxz hyz
    have hvc : ¬ G.Uncovered M v := fun h' => (hz v h').elim h.dx hvz
    obtain ⟨k₂, g₂, hk₂, hcv, n1, n2, n3⟩ := exists_free_arm hG.toCubic3 (h.hg'.mem hfE).2 hvc
      (h.hg'.symm.mem_cut_left hfE h.dy) hf
    obtain ⟨c₂, d₂, h₂⟩ := h.second hG.toCubic3 hn hcv n1 n2 n3
    refine ⟨i, hi, hif, fun j hj _ => hmin j hj, ?_⟩
    have op := h₂.step_rate hG ih hM hw hf {i} (h₂.balanced_new hG hf (z := y) hF
      (sdiff_subset.trans newPaid_subset) fun u hu => by
        rcases h₂.uncovered_new hl hf (sdiff_subset.trans newPaid_subset) hu with h' | h' | h'
        · rcases hz u h' with rfl | rfl
          · exact absurd ((mem_sdiff.1 (newPaid_subset
              (mem_sdiff.1 (hu.2 (h₂.short_mem hl))).1)).1) hr
          · have := hu.2 (h₂.cut_single_mem hl hu.1 hi hif hie fun h' => hk₂ (h' ▸ hiM))
            simp at this
        · exact absurd he h'.2
        · exact Or.inr h'.1)
    have l2 := shortLoss_le (M := M) w (e := f) (f := g₂) hf0
    simp only [fullLoss, he, hk₂, l4, ite_true, ite_false, inter_singleton_of_mem hiM,
      sum_singleton] at op
    refine op.mono ?_
    simp only [qRate, kGain]
    linarith

/-- **The second choice is blocked.** The better of the two centers gains nothing negative. -/
theorem blocked_gain (hG : G.CubicAtom) (hn : 3 ≤ G.verts.card) (ih : RateBelow V E G.verts.card)
    (ih' : BonusBelow V E G.verts.card) (hM : M ⊆ G.edges) (hw : ∀ f ∈ M, 0 ≤ w f)
    (h : G.Config x y a b w' v e k g r f) (hx : G.Uncovered M x) (hzU : G.Uncovered M z)
    (hxz : z ≠ x) (hz : ∀ u, G.Uncovered M u → u = x ∨ u = z) (hr : r ∉ M) (hf : f ∈ M)
    (hF : ¬ G.Forbidden M x z y a b) (hbl : G.Blocked M y z v x w') (hk : w k ≤ w e)
    {i₁ i₂ : E} (h1 : i₁ ∈ G.cut G.edges {z}) (h2 : i₂ ∈ G.cut G.edges {z}) (h12 : i₁ ≠ i₂)
    (hw1 : w i₁ ≤ w e) (hw2 : w i₂ ≤ w e) : Saves G M w (qRate * ∑ f ∈ M, w f) := by
  obtain ⟨i, hi, hif, hmin, op2⟩ := blocked_second hG hn ih hM hw h hx hzU hxz hz hr hf
  have op1 := blocked_first hG ih' hM hw h hx hzU hxz hz hr hf hF hbl hk hmin
  have hi0 := hw i (hzU.2 hi)
  have hie : w i ≤ w e := by
    by_cases h' : i₁ = f
    · exact (hmin i₂ h2 fun h'' => h12 (h'.trans h''.symm)).trans hw2
    · exact (hmin i₁ h1 h').trans hw1
  rcases le_total (w e + w i) ((kGain - 1) * w f) with ht | ht
  · refine op2.mono ?_
    simp only [qRate, kGain] at ht ⊢
    linarith
  · refine op1.mono ?_
    simp only [qRate, kGain, βGain] at ht ⊢
    linarith

/-- The configuration at a paid edge from an uncovered vertex to a covered one. -/
theorem exists_center (hG : G.Cubic3) (hn : 3 ≤ G.verts.card) (hM : M ⊆ G.edges)
    (hx : G.Uncovered M x) (hc : G.cut G.edges {x} = {e, k, g}) (h1 : e ≠ k) (h2 : e ≠ g)
    (h3 : k ≠ g) (je : G.Joins e x y) (jk : G.Joins k x a) (jg : G.Joins g x b)
    (hy : ¬ G.Uncovered M y) : ∃ w' v r f, G.Config x y a b w' v e k g r f ∧ r ∉ M := by
  have he : e ∈ M := hx.2 (by rw [hc]; simp)
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  obtain ⟨r, f, hr, hcy, n1, n2, n3⟩ :=
    exists_free_arm hG (je.mem (hM he)).2 hy (je.symm.mem_cut_left (hM he) hxy.symm) he
  obtain ⟨c, d, h⟩ := hG.exists_config hn je jk jg hc hcy h1 h2 h3 n1 n2 n3
  exact ⟨c, d, r, f, h, hr⟩

/-- **Exactly one uncovered vertex.** The gain is `β w j` for every edge `j` at that vertex. -/
theorem one_defect (hG : G.CubicAtom) (hn : 3 ≤ G.verts.card) (ih : RateBelow V E G.verts.card)
    (hM : M ⊆ G.edges) (hw : ∀ f ∈ M, 0 ≤ w f) (hx : G.Uncovered M x)
    (hz : ∀ u, G.Uncovered M u → u = x) :
    ∃ e ∈ G.cut G.edges {x}, (∀ j ∈ G.cut G.edges {x}, w j ≤ w e) ∧
      Saves G M w (qRate * (∑ f ∈ M, w f + βGain * w e)) := by
  obtain ⟨e, he, hmax⟩ := exists_max_image (G.cut G.edges {x}) w
    (card_pos.1 (by rw [hG.cubic x hx.1]; norm_num))
  refine ⟨e, he, hmax, ?_⟩
  obtain ⟨k, hk, hke⟩ := exists_mem_ne (s := G.cut G.edges {x})
    (by rw [hG.cubic x hx.1]; norm_num) e
  obtain ⟨g, hc, n2, n3⟩ := exists_third (hG.cubic x hx.1) he hk hke.symm
  obtain ⟨y, je, hyx⟩ := exists_end he
  obtain ⟨a, jk, -⟩ := exists_end hk
  obtain ⟨b, jg, -⟩ := exists_end (G := G) (x := x) (f := g) (by rw [hc]; simp)
  obtain ⟨w', v, r, f, h, hr⟩ := exists_center hG.toCubic3 hn hM hx hc hke.symm n2 n3 je jk jg
    fun h' => hyx (hz y h')
  refine unblocked_gain (z := x) hG hn ih hM hw h hx (fun u hu => Or.inl (hz u hu)) hr ?_
    (hmax k hk) fun _ => ?_
  · rintro ⟨T, -, -, -, t1, t2, -⟩; exact t2 t1
  · rintro (h' | ⟨T, -, -, -, t1, -, -, t2, -⟩)
    exacts [h.dx h', t2 t1]

/-- Two uncovered vertices, once a dearest admissible direction has been chosen. -/
theorem two_defects_aux (hG : G.CubicAtom) (hn : 3 ≤ G.verts.card)
    (ih : RateBelow V E G.verts.card) (ih' : BonusBelow V E G.verts.card) (hM : M ⊆ G.edges)
    (hw : ∀ f ∈ M, 0 ≤ w f) (hx : G.Uncovered M x) (hzU : G.Uncovered M z) (hxz : z ≠ x)
    (hz : ∀ u, G.Uncovered M u → u = x ∨ u = z) (hc : G.cut G.edges {x} = {e, k, g}) (h1 : e ≠ k)
    (h2 : e ≠ g) (h3 : k ≠ g) (je : G.Joins e x y) (jk : G.Joins k x a) (jg : G.Joins g x b)
    (hy : ¬ G.Uncovered M y) (hF : ¬ G.Forbidden M x z y a b) (hk : w k ≤ w e)
    {i₁ i₂ : E} (hi1 : i₁ ∈ G.cut G.edges {z}) (hi2 : i₂ ∈ G.cut G.edges {z}) (h12 : i₁ ≠ i₂)
    (hw1 : w i₁ ≤ w e) (hw2 : w i₂ ≤ w e) : Saves G M w (qRate * ∑ f ∈ M, w f) := by
  obtain ⟨w', v, r, f, h, hr⟩ := exists_center hG.toCubic3 hn hM hx hc h1 h2 h3 je jk jg hy
  by_cases hb : f ∈ M ∧ G.Blocked M y z v x w'
  · exact blocked_gain hG hn ih ih' hM hw h hx hzU hxz hz hr hb.1 hF hb.2 hk hi1 hi2 h12 hw1 hw2
  · refine (unblocked_gain hG hn ih hM hw h hx hz hr hF hk fun hf hbl => hb ⟨hf, hbl⟩).mono ?_
    have := hw e (hx.2 (by rw [hc]; simp))
    simp only [qRate, βGain]
    linarith

/-- **Two uncovered vertices.** -/
theorem two_defects (hG : G.CubicAtom) (hn : 3 ≤ G.verts.card) (ih : RateBelow V E G.verts.card)
    (ih' : BonusBelow V E G.verts.card) (hM : M ⊆ G.edges) (hw : ∀ f ∈ M, 0 ≤ w f)
    (hx : G.Uncovered M x) (hzU : G.Uncovered M z) (hxz : z ≠ x)
    (hz : ∀ u, G.Uncovered M u → u = x ∨ u = z) : Saves G M w (qRate * ∑ f ∈ M, w f) := by
  have hz' : ∀ u, G.Uncovered M u → u = z ∨ u = x := fun u hu => (hz u hu).symm
  obtain ⟨e₁, e₂, g, y₁, y₂, y₃, hc, h12, h1g, h2g, j1, j2, j3, c1, c2, F1, F2⟩ :=
    two_directions hG hn hx hz
  obtain ⟨i₁, i₂, l, u₁, u₂, u₃, hd, k12, k1l, k2l, m1, m2, m3, d1, d2, G1, G2⟩ :=
    two_directions hG hn hzU hz'
  have hc' : G.cut G.edges {x} = {e₂, e₁, g} := by rw [hc]; ext; simp; tauto
  have hd' : G.cut G.edges {z} = {i₂, i₁, l} := by rw [hd]; ext; simp; tauto
  have a1 : e₁ ∈ G.cut G.edges {x} := by rw [hc]; simp
  have a2 : e₂ ∈ G.cut G.edges {x} := by rw [hc]; simp
  have b1 : i₁ ∈ G.cut G.edges {z} := by rw [hd]; simp
  have b2 : i₂ ∈ G.cut G.edges {z} := by rw [hd]; simp
  rcases le_total (w e₁) (w e₂) with p | p <;> rcases le_total (w i₁) (w i₂) with q | q
  · rcases le_total (w e₂) (w i₂) with t | t
    · exact two_defects_aux hG hn ih ih' hM hw hzU hx hxz.symm hz' hd' k12.symm k2l k1l m2 m1 m3 d2
        G2 q a1 a2 h12 (p.trans t) t
    · exact two_defects_aux hG hn ih ih' hM hw hx hzU hxz hz hc' h12.symm h2g h1g j2 j1 j3 c2 F2 p
        b1 b2 k12 (q.trans t) t
  · rcases le_total (w e₂) (w i₁) with t | t
    · exact two_defects_aux hG hn ih ih' hM hw hzU hx hxz.symm hz' hd k12 k1l k2l m1 m2 m3 d1 G1 q
        a1 a2 h12 (p.trans t) t
    · exact two_defects_aux hG hn ih ih' hM hw hx hzU hxz hz hc' h12.symm h2g h1g j2 j1 j3 c2 F2 p
        b1 b2 k12 t (q.trans t)
  · rcases le_total (w e₁) (w i₂) with t | t
    · exact two_defects_aux hG hn ih ih' hM hw hzU hx hxz.symm hz' hd' k12.symm k2l k1l m2 m1 m3 d2
        G2 q a1 a2 h12 t (p.trans t)
    · exact two_defects_aux hG hn ih ih' hM hw hx hzU hxz hz hc h12 h1g h2g j1 j2 j3 c1 F1 p b1 b2
        k12 (q.trans t) t
  · rcases le_total (w e₁) (w i₁) with t | t
    · exact two_defects_aux hG hn ih ih' hM hw hzU hx hxz.symm hz' hd k12 k1l k2l m1 m2 m3 d1 G1 q
        a1 a2 h12 t (p.trans t)
    · exact two_defects_aux hG hn ih ih' hM hw hx hzU hxz hz hc h12 h1g h2g j1 j2 j3 c1 F1 p b1 b2
        k12 t (q.trans t)

/-- **Base case.** On two vertices joined by three edges, a dearest edge saves a third. -/
theorem two_vertices_saves (hG : G.Cubic3) (hn : G.verts.card = 2) (hM : M ⊆ G.edges)
    (hw : ∀ f ∈ M, 0 ≤ w f) : Saves G M w (1 / 3 * ∑ f ∈ M, w f) := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, le_rfl, fun S h1 h2 h3 => ?_, by simp⟩
    rw [sdiff_empty]; exact le_trans (by norm_num) (hG.conn S h1 h2 h3)
  obtain ⟨e, he, hmax⟩ := exists_max_image M w hne
  refine ⟨{e}, singleton_subset_iff.2 he, cutTwo_sdiff_singleton hG.conn e, ?_⟩
  obtain ⟨u, v, huv, hv⟩ := card_eq_two.1 hn
  have hcut : G.edges ⊆ G.cut G.edges {u} := by
    intro f hf
    have h1 := G.src_mem f hf
    have h2 := G.tgt_mem f hf
    have h4 := hG.loopless f hf
    rw [mem_cut, Crosses, mem_singleton, mem_singleton]
    rw [hv, mem_insert, mem_singleton] at h1 h2
    refine ⟨hf, fun h => ?_⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h4 (h1.trans h2.symm)
    · exact huv ((h.1 h1).symm.trans h2)
    · exact huv ((h.2 h2).symm.trans h1)
    · exact h4 (h1.trans h2.symm)
  have h3 : M.card ≤ 3 := by
    rw [← hG.cubic u (by simp [hv])]
    exact card_le_card (hM.trans hcut)
  have h4 := sum_le_card_nsmul M w (w e) hmax
  have h5 : (M.card : ℚ) ≤ 3 := by exact_mod_cast h3
  have h6 := mul_le_mul_of_nonneg_right h5 (hw e he)
  rw [nsmul_eq_mul] at h4
  rw [sum_singleton]
  linarith

end Atom

/-! ### The induction over all cubic 3-edge-connected multigraphs -/

/-- An essential 3-edge cut stays essential when lifted from a cap. -/
theorem NoPaidCut.cap (h : NoPaidCut G M) {S : Finset V} (hS : G.Essential S) {r : V} :
    NoPaidCut (G.cap S r) (M ∩ (G.cap S r).edges) := by
  intro T hT hT3 hTM
  rw [cap_cut_edges] at hT3 hTM
  have h2 := two_le_lift (G := G) (r := r) hS.1 hS.2.2 hT.1 hT.2.1 hT.2.2
  exact h _ ⟨lift_subset hS.1 T, h2.1, h2.2⟩ hT3 (hTM.trans inter_subset_left)

/-- The bonus position passes to caps, since the new vertex is covered. -/
theorem BonusAt.cap {j : E} (h : BonusAt G M j) (hno : NoPaidCut G M) {S : Finset V}
    (hS : G.Essential S) (h3 : (G.cut G.edges S).card = 3) {r : V} (hrS : r ∉ S) :
    BonusAt (G.cap S r) (M ∩ (G.cap S r).edges) j := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun v hv => ?_⟩
  obtain ⟨hv1, hv2⟩ := hv
  rw [cap_cut_edges] at hv2 ⊢
  rcases mem_insert.1 hv1 with rfl | hvS
  · rw [lift_singleton_cap hrS, cut_compl le_rfl] at hv2
    exact absurd (hv2.trans inter_subset_left) (hno S hS h3)
  · rw [lift_singleton_mem hrS hvS] at hv2 ⊢
    exact hx v ⟨hS.1 hvS, hv2.trans inter_subset_left⟩

/-- A graph with a bonus position is balanced. -/
theorem BonusAt.balanced {j : E} (h : BonusAt G M j) (hno : NoPaidCut G M) (hV : G.verts.Nonempty) :
    G.Balanced M := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨u, hu⟩ := hV
  by_cases hxv : x ∈ G.verts
  · exact ⟨x, hxv, x, hxv, fun v hv => Or.inl (hx v hv).1, fun S h1 h2 h3 => absurd h3 (hno S h1 h2)⟩
  · exact ⟨u, hu, u, hu, fun v hv => absurd ((hx v hv).1 ▸ hv.1) hxv,
      fun S h1 h2 h3 => absurd h3 (hno S h1 h2)⟩

/-- Both sides of an essential 3-edge cut, with representatives and smaller caps. -/
theorem exists_split {S : Finset V} (hS : G.Essential S) (h3 : (G.cut G.edges S).card = 3) :
    ∃ r ∈ G.verts, r ∉ S ∧ ∃ r' ∈ S, r' ∈ G.verts ∧ r' ∉ G.verts \ S ∧ G.Essential (G.verts \ S) ∧
      (G.cut G.edges (G.verts \ S)).card = 3 ∧ (insert r S).card < G.verts.card ∧
      2 ≤ (insert r S).card ∧ (insert r' (G.verts \ S)).card < G.verts.card ∧
      2 ≤ (insert r' (G.verts \ S)).card := by
  obtain ⟨r, hr⟩ := card_pos.1 (by have := hS.2.2; omega : 0 < (G.verts \ S).card)
  obtain ⟨r', hr'⟩ := hS.proper.1
  rw [mem_sdiff] at hr
  have hcard := card_sdiff_add_card_eq_card hS.1
  have hrS' : r' ∉ G.verts \ S := by simp [hr']
  have s1 := hS.2.1
  have s2 := hS.2.2
  refine ⟨r, hr.1, hr.2, r', hr', hS.1 hr', hrS', ⟨sdiff_subset, hS.2.2, ?_⟩, ?_, ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self hS.1]; exact hS.2.1
  · rw [cut_compl le_rfl, h3]
  · rw [card_insert_of_notMem hr.2, card_insert_of_notMem hrS']; omega

theorem qRate_pos : (0 : ℚ) < qRate := by norm_num [qRate]

/-- The two inductive statements together. -/
theorem rates (n : ℕ) : RateBelow V E n ∧ BonusBelow V E n := by
  induction n with
  | zero => exact ⟨fun G M h => absurd h (Nat.not_lt_zero _), fun G M j h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih
  have q0 := qRate_pos
  -- the atoms
  have atoms : ∀ (G : Multigraph V E) (M : Finset E), G.verts.card < n + 1 → 2 ≤ G.verts.card →
      G.CubicAtom → M ⊆ G.edges → G.Balanced M → HasRate G M (fun _ => qRate) ∧
        ∀ j ∈ M, BonusAt G M j → HasRate G M (bonusRate j) := by
    intro G M hn h2 hG hM hbal
    have ih1' : RateBelow V E G.verts.card := fun G' M' h => ih1 G' M' (by omega)
    have ih2' : BonusBelow V E G.verts.card := fun G' M' j h => ih2 G' M' j (by omega)
    rcases Nat.lt_or_ge G.verts.card 3 with hlt | h3
    · -- the triple edge
      have hb : ∀ w : E → ℚ, (∀ e ∈ M, 0 ≤ w e) → Saves G M w (1 / 3 * ∑ f ∈ M, w f) := fun w hw =>
        two_vertices_saves hG.toCubic3 (by omega) hM hw
      constructor
      · intro w hw
        refine (hb w hw).mono ?_
        have := sum_nonneg hw
        rw [← mul_sum]; simp only [qRate]; linarith
      · intro j hj _ w hw
        refine (hb w hw).mono ?_
        have := single_le_sum hw hj
        have := sum_nonneg hw
        rw [bonus_sum hj]; simp only [qRate, βGain]; linarith
    by_cases hcov : ∃ x, G.Uncovered M x
    · obtain ⟨x, hx⟩ := hcov
      constructor
      · intro w hw
        rw [← mul_sum]
        obtain ⟨z, hz⟩ : ∃ z, ∀ v, G.Uncovered M v → v = x ∨ v = z := by
          obtain ⟨p, -, q, -, hu, -⟩ := hbal
          rcases hu x hx with rfl | rfl
          · exact ⟨q, hu⟩
          · exact ⟨p, fun v hv => (hu v hv).symm⟩
        by_cases hone : ∀ u, G.Uncovered M u → u = x
        · obtain ⟨e, he, -, hs⟩ := one_defect hG h3 ih1' hM hw hx hone
          refine hs.mono ?_
          have := hw e (hx.2 he)
          simp only [qRate, βGain]; linarith
        · push Not at hone
          obtain ⟨u, hu, hux⟩ := hone
          have := (hz u hu).resolve_left hux
          subst this
          exact two_defects hG h3 ih1' ih2' hM hw hx hu hux hz
      · rintro j hj ⟨x', hx'⟩ w hw
        have hxx := (hx' x hx).1
        subst hxx
        obtain ⟨e, he, hmax, hs⟩ := one_defect hG h3 ih1' hM hw hx fun u hu => (hx' u hu).1
        refine hs.mono ?_
        have := hmax j (hx' _ hx).2
        rw [bonus_sum hj]; simp only [qRate, βGain]; linarith
    · push Not at hcov
      have key : ∀ w : E → ℚ, (∀ e ∈ M, 0 ≤ w e) → ∀ j ∈ M,
          Saves G M w (qRate * ∑ f ∈ M, w f + qRate * βGain * w j) := by
        intro w hw j hj
        obtain ⟨e, he, hmax⟩ := exists_max_image M w ⟨j, hj⟩
        refine (covered_gain hG h3 ih1' hM hw hcov he hmax).mono ?_
        have := hmax j hj
        have := hw e he
        simp only [qRate, βGain, kGain]; linarith
      constructor
      · intro w hw
        rw [← mul_sum]
        rcases M.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
        · refine ⟨∅, le_rfl, fun S h1 h2 h3 => ?_, by simp⟩
          rw [sdiff_empty]; exact le_trans (by norm_num) (hG.conn S h1 h2 h3)
        · refine (key w hw j hj).mono ?_
          have := hw j hj
          simp only [qRate, βGain]; linarith
      · intro j hj _ w hw
        rw [bonus_sum hj]
        exact key w hw j hj
  constructor
  · -- without bonus
    intro G M hn h2 hG hM hbal
    by_cases hess : ∃ S, G.Essential S ∧ (G.cut G.edges S).card = 3
    · obtain ⟨S, hS, h3⟩ := hess
      obtain ⟨r, hr, hrS, r', hr', hrv', hrS', hS', h3', c1, c2, c3, c4⟩ := exists_split hS h3
      exact splice_rate hG hS.1 hr hrS hr' h3 hM (fun _ _ => q0.le)
        (ih1 _ _ (by simpa [Multigraph.cap] using (by omega : (insert r S).card < n)) c2
          (hG.cap hS.1 hr hrS h3) inter_subset_right (hbal.cap hS h3 hr hrS))
        (ih1 _ _ (by simpa [Multigraph.cap] using
            (by omega : (insert r' (G.verts \ S)).card < n)) c4
          (hG.cap hS'.1 hrv' hrS' h3') inter_subset_right (hbal.cap hS' h3' hrv' hrS'))
    · exact (atoms G M hn h2 ⟨hG, fun S hS h3 => hess ⟨S, hS, h3⟩⟩ hM hbal).1
  · -- with bonus
    intro G M j hn h2 hG hM hno hj hb
    have hV : G.verts.Nonempty := card_pos.1 (by omega)
    by_cases hess : ∃ S, G.Essential S ∧ (G.cut G.edges S).card = 3
    · obtain ⟨S, hS, h3⟩ := hess
      obtain ⟨r, hr, hrS, r', hr', hrv', hrS', hS', h3', c1, c2, c3, c4⟩ := exists_split hS h3
      have side : ∀ {T : Finset V} {s : V}, G.Essential T → (G.cut G.edges T).card = 3 →
          s ∈ G.verts → s ∉ T → (insert s T).card < G.verts.card → 2 ≤ (insert s T).card →
          HasRate (G.cap T s) (M ∩ (G.cap T s).edges) (bonusRate j) := by
        intro T s hT hT3 hs hsT d1 d2
        have hb' := hb.cap hno hT hT3 hsT
        have hno' := hno.cap hT (r := s)
        have hc' := hG.cap hT.1 hs hsT hT3
        by_cases hjE : j ∈ (G.cap T s).edges
        · exact ih2 _ _ j (lt_of_lt_of_le d1 (by omega)) d2 hc' inter_subset_right hno'
            (mem_inter.2 ⟨hj, hjE⟩) hb'
        · refine (ih1 _ _ (lt_of_lt_of_le d1 (by omega)) d2 hc' inter_subset_right
            (hb'.balanced hno' ⟨s, mem_insert_self _ _⟩)).congr fun e he => ?_
          rw [bonusRate, ite_eq_right]
          rintro rfl; exact hjE (mem_inter.1 he).2
      refine splice_rate hG hS.1 hr hrS hr' h3 hM (fun e _ => ?_) (side hS h3 hr hrS c1 c2)
        (side hS' h3' hrv' hrS' c3 c4)
      unfold bonusRate; split_ifs <;> norm_num [qRate, βGain]
    · exact (atoms G M hn h2 ⟨hG, fun S hS h3 => hess ⟨S, hS, h3⟩⟩ hM (hb.balanced hno hV)).2 j hj hb

/-- **The balanced cubic theorem at rate `22/85`.** Every loopless cubic 3-edge-connected multigraph
with a balanced free/paid partition has, for all nonnegative prices, a deletion that saves
`22/85` of the total. -/
theorem rate_balanced (h2 : 2 ≤ G.verts.card) (hG : G.Cubic3) (hM : M ⊆ G.edges)
    (hbal : G.Balanced M) : HasRate G M fun _ => qRate :=
  (rates (G.verts.card + 1)).1 G M (Nat.lt_succ_self _) h2 hG hM hbal

/-- The version with a bonus `β w j` at one label. -/
theorem rate_bonus (h2 : 2 ≤ G.verts.card) (hG : G.Cubic3) (hM : M ⊆ G.edges)
    (hno : NoPaidCut G M) {j : E} (hj : j ∈ M) (hb : BonusAt G M j) : HasRate G M (bonusRate j) :=
  (rates (G.verts.card + 1)).2 G M j (Nat.lt_succ_self _) h2 hG hM hno hj hb

/-- The uncovered vertices of `G` for the paid set `M`. -/
def defects (G : Multigraph V E) (M : Finset E) : Finset V :=
  G.verts.filter fun v => G.cut G.edges {v} ⊆ M

theorem mem_defects {v : V} : v ∈ defects G M ↔ G.Uncovered M v := by simp [defects, Uncovered]

/-- **Theorem 1 (weighted atom theorem).** Let `G` be a cubic atom with at most two uncovered
vertices and let `w ≥ 0` be prices on the paid labels, with total `W`. Some deletion `D` of paid
labels leaves `G` spanning 2-edge-connected and saves at least `(22/85) (W + B)`, where
* `B = (k - 2) max w`, with `k = 63/22`, if no vertex is uncovered and `G` has at least four vertices;
* `B = β max w`, with `β = 295/1386`, if no vertex is uncovered, for every order;
* `B = β max w` over the edges at `x`, if `x` is the only uncovered vertex;
* `B = 0` in all cases.
Each maximum is written as a bound for every label `i` in its range. -/
theorem weighted_atom (hG : G.CubicAtom) (h2 : 2 ≤ G.verts.card) (hM : M ⊆ G.edges)
    (hU : (defects G M).card ≤ 2) (w : E → ℚ) (hw : ∀ e ∈ M, 0 ≤ w e) :
    ∃ D ⊆ M, G.TwoEdgeConnected (G.edges \ D) ∧
      22 / 85 * ∑ e ∈ M, w e ≤ ∑ e ∈ D, w e ∧
      (defects G M = ∅ → 4 ≤ G.verts.card → ∀ i ∈ M,
        22 / 85 * (∑ e ∈ M, w e + (63 / 22 - 2) * w i) ≤ ∑ e ∈ D, w e) ∧
      (defects G M = ∅ → ∀ i ∈ M,
        22 / 85 * (∑ e ∈ M, w e + 295 / 1386 * w i) ≤ ∑ e ∈ D, w e) ∧
      (∀ x, defects G M = {x} → ∀ i ∈ G.cut G.edges {x},
        22 / 85 * (∑ e ∈ M, w e + 295 / 1386 * w i) ≤ ∑ e ∈ D, w e) := by
  have fin : ∀ {D : Finset E}, G.CutTwo (G.edges \ D) → G.TwoEdgeConnected (G.edges \ D) :=
    fun h => (twoEdgeConnected_iff_cutTwo sdiff_subset).2 h
  have hrates := rates (V := V) (E := E) G.verts.card
  rcases (defects G M).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · have hcov : ∀ v, ¬ G.Uncovered M v := fun v hv => by
      have := mem_defects.2 hv; simp [h0] at this
    have hns : ∀ x : V, defects G M ≠ {x} := fun x h =>
      (singleton_nonempty x).ne_empty (h.symm.trans h0)
    rcases M.eq_empty_or_nonempty with rfl | hne
    · refine ⟨∅, le_rfl, fin fun S h1 h2 h3 => ?_, by simp, by simp, by simp,
        fun x h => absurd h (hns x)⟩
      rw [sdiff_empty]; exact le_trans (by norm_num) (hG.conn S h1 h2 h3)
    obtain ⟨e, he, hmax⟩ := exists_max_image M w hne
    have he0 := hw e he
    rcases Nat.lt_or_ge G.verts.card 3 with hlt | h3
    · obtain ⟨D, d1, d2, d3⟩ := two_vertices_saves hG.toCubic3 (by omega) hM hw
      have hW := sum_nonneg hw
      refine ⟨D, d1, fin d2, by linarith, fun _ h4 => by omega, fun _ i hi => ?_,
        fun x h => absurd h (hns x)⟩
      have := single_le_sum hw hi
      linarith
    · obtain ⟨D, d1, d2, d3⟩ := covered_gain hG h3 hrates.1 hM hw hcov he hmax
      simp only [qRate, kGain] at d3
      refine ⟨D, d1, fin d2, by linarith, fun _ _ i hi => ?_, fun _ i hi => ?_,
        fun x h => absurd h (hns x)⟩ <;>
      · have := hmax i hi
        linarith
  · have hxU := mem_defects.1 hx
    have hne : defects G M ≠ ∅ := ne_empty_of_mem hx
    have h3 : 3 ≤ G.verts.card ∨ G.verts.card = 2 := by omega
    by_cases hone : ∀ u, G.Uncovered M u → u = x
    · rcases h3 with h3 | h3
      · obtain ⟨e, he, hmax, D, d1, d2, d3⟩ := one_defect hG h3 hrates.1 hM hw hxU hone
        have he0 := hw e (hxU.2 he)
        simp only [qRate, βGain] at d3
        refine ⟨D, d1, fin d2, by linarith, fun h => absurd h hne, fun h => absurd h hne,
          fun x' h i hi => ?_⟩
        have hx' : x = x' := by simpa [h] using hx
        subst hx'
        have := hmax i hi
        linarith
      · obtain ⟨D, d1, d2, d3⟩ := two_vertices_saves hG.toCubic3 h3 hM hw
        have hW := sum_nonneg hw
        refine ⟨D, d1, fin d2, by linarith, fun h => absurd h hne, fun h => absurd h hne,
          fun x' h i hi => ?_⟩
        have hx' : x = x' := by simpa [h] using hx
        subst hx'
        have := single_le_sum hw (hxU.2 hi)
        linarith
    · have hns : ∀ x' : V, defects G M ≠ {x'} := fun x' h => hone fun u hu => by
        have h1 := mem_defects.2 hu
        rw [h, mem_singleton] at h1 hx
        rw [h1, hx]
      push Not at hone
      obtain ⟨z, hzU, hzx⟩ := hone
      have hz : ∀ u, G.Uncovered M u → u = x ∨ u = z := by
        intro u hu
        by_contra hcon
        push Not at hcon
        have hsub : ({x, z, u} : Finset V) ⊆ defects G M := by
          intro i hi; simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          exacts [hx, mem_defects.2 hzU, mem_defects.2 hu]
        have h3 : ({x, z, u} : Finset V).card = 3 :=
          card_eq_three.2 ⟨x, z, u, hzx.symm, hcon.1.symm, hcon.2.symm, rfl⟩
        have := card_le_card hsub
        omega
      have hs : Saves G M w (22 / 85 * ∑ e ∈ M, w e) := by
        rcases h3 with h3 | h3
        · exact two_defects hG h3 hrates.1 hrates.2 hM hw hxU hzU hzx hz
        · refine (two_vertices_saves hG.toCubic3 h3 hM hw).mono ?_
          have := sum_nonneg hw
          linarith
      obtain ⟨D, d1, d2, d3⟩ := hs
      exact ⟨D, d1, fin d2, d3, fun h => absurd h hne, fun h => absurd h hne,
        fun x' h => absurd h (hns x')⟩

end CrownJewels
