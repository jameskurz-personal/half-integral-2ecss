module

public import CrownJewels.AtomTheorem

/-!
# Prices: the weighted form of an omission law, and splicing without duality

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

`Saves G M w s` says that some set `D ⊆ M` can be deleted from `G`, leaving a spanning
2-edge-connected subgraph, with total saving `w(D) ≥ s`. `HasRate G M ρ` says that this holds with
`s = ∑ ρ e * w e` for every nonnegative price vector `w`. This is the price form of a law that omits
each `e ∈ M` with probability at least `ρ e`.

`splice_rate` glues rates across a 3-edge cut. It replaces the coupling of two laws by one round of
port prices, so the induction on prices never needs linear programming duality.
-/

@[expose] public section

namespace CrownJewels

open Finset Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {M : Finset E}

/-- Some deletion `D ⊆ M` leaves `G` spanning 2-edge-connected and saves at least `s`. -/
def Saves (G : Multigraph V E) (M : Finset E) (w : E → ℚ) (s : ℚ) : Prop :=
  ∃ D ⊆ M, G.CutTwo (G.edges \ D) ∧ s ≤ ∑ e ∈ D, w e

/-- For every nonnegative price vector some deletion saves at least `∑ ρ e * w e`. -/
def HasRate (G : Multigraph V E) (M : Finset E) (ρ : E → ℚ) : Prop :=
  ∀ w : E → ℚ, (∀ e ∈ M, 0 ≤ w e) → Saves G M w (∑ e ∈ M, ρ e * w e)

theorem Saves.mono {w : E → ℚ} {s t : ℚ} (h : Saves G M w s) (hst : t ≤ s) : Saves G M w t := by
  obtain ⟨D, h1, h2, h3⟩ := h
  exact ⟨D, h1, h2, hst.trans h3⟩

theorem HasRate.congr {ρ ρ' : E → ℚ} (h : HasRate G M ρ) (hρ : ∀ e ∈ M, ρ e = ρ' e) :
    HasRate G M ρ' := fun w hw =>
  (h w hw).mono (sum_congr rfl fun e he => by rw [hρ e he]).le

/-- A law gives the corresponding rate. -/
theorem HasLaw.hasRate {ρ : E → ℚ} (h : HasLaw G M ρ) : HasRate G M ρ := by
  obtain ⟨Ω, i, p, D, h1, h2, h3, h4⟩ := h
  intro w _
  by_contra hcon
  have hlt : ∀ ω, p ω ≠ 0 → ∑ e ∈ D ω, w e < ∑ e ∈ M, ρ e * w e := fun ω hω => by
    by_contra h
    exact hcon ⟨D ω, (h3 ω hω).1, (h3 ω hω).2, not_lt.1 h⟩
  have hexp : ∑ ω, p ω * ∑ e ∈ D ω, w e = ∑ e ∈ M, ρ e * w e := by
    have : ∀ ω, p ω * ∑ e ∈ D ω, w e = ∑ e ∈ M, (if e ∈ D ω then p ω else 0) * w e := fun ω => by
      by_cases hω : p ω = 0
      · simp [hω]
      · rw [← inter_eq_right.2 (h3 ω hω).1, ← filter_mem_eq_inter, sum_filter, mul_sum]
        refine sum_congr rfl fun e he => ?_
        by_cases h : e ∈ D ω <;> simp [h, he]
    rw [sum_congr rfl fun ω _ => this ω, sum_comm]
    refine sum_congr rfl fun e he => ?_
    rw [← sum_mul, h4 e he]
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, p ω ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at h2
  have : ∑ ω, p ω * ∑ e ∈ D ω, w e < ∑ ω, p ω * ∑ e ∈ M, ρ e * w e := by
    refine sum_lt_sum (fun ω _ => ?_) ⟨ω₀, mem_univ _, ?_⟩
    · by_cases hω : p ω = 0
      · simp [hω]
      · exact mul_le_mul_of_nonneg_left (hlt ω hω).le (h1 ω)
    · exact mul_lt_mul_of_pos_left (hlt ω₀ hω₀) (lt_of_le_of_ne (h1 ω₀) (Ne.symm hω₀))
  rw [← sum_mul, h2, one_mul, hexp] at this
  exact lt_irrefl _ this

/-- **Splicing rates across a 3-edge cut.** For each port `c`, let `φ c` be the best internal saving
on the second side when `c` is omitted, and `v₀` the best one when no port is omitted. Offering the
second side the port prices `v₀ - φ c` bounds `v₀` from below. The first side is then solved with
port prices `w c + φ c - v₀`. -/
theorem splice_rate {S : Finset V} {r r' : V} (hG : G.Cubic3) (hS : S ⊆ G.verts)
    (hr : r ∈ G.verts) (hrS : r ∉ S) (hr' : r' ∈ S) (h3 : (G.cut G.edges S).card = 3)
    (hM : M ⊆ G.edges) {ρ : E → ℚ} (hρ : ∀ e ∈ M, 0 ≤ ρ e)
    (h1 : HasRate (G.cap S r) (M ∩ (G.cap S r).edges) ρ)
    (h2 : HasRate (G.cap (G.verts \ S) r') (M ∩ (G.cap (G.verts \ S) r').edges) ρ) :
    HasRate G M ρ := by
  classical
  intro w hw
  have hrS' : r' ∉ G.verts \ S := by simp [hr']
  set C := G.cut G.edges S with hC
  have hC' : G.cut G.edges (G.verts \ S) = C := cut_compl le_rfl S
  have hcub2 := hG.cap (r := r') sdiff_subset (hS hr') hrS' (by rw [hC', h3])
  set E₁ := (G.cap S r).edges with hE₁
  set E₂ := (G.cap (G.verts \ S) r').edges with hE₂
  have hCe1 : C ⊆ E₁ := fun e he => by
    rw [hC, mem_cut, Crosses] at he; rw [hE₁, mem_cap_edges]; exact ⟨he.1, by tauto⟩
  have hCe2 : C ⊆ E₂ := fun e he => by
    rw [hC, mem_cut, Crosses] at he; rw [hE₂, mem_cap_edges, mem_sdiff, mem_sdiff]
    exact ⟨he.1, by have := G.src_mem e he.1; have := G.tgt_mem e he.1; tauto⟩
  have hinter : ∀ e, e ∈ E₁ → e ∈ E₂ → e ∈ C := by
    intro e h1 h2
    rw [hE₁, mem_cap_edges] at h1
    rw [hE₂, mem_cap_edges] at h2
    simp only [mem_sdiff] at h2
    rw [hC, mem_cut, Crosses]
    exact ⟨h1.1, by tauto⟩
  have hunion : ∀ e ∈ G.edges, e ∈ E₁ ∨ e ∈ E₂ := by
    intro e he
    simp only [hE₁, hE₂, mem_cap_edges, mem_sdiff]
    have := G.src_mem e he
    tauto
  -- gluing two deletions with the same trace
  have glue : ∀ D₁ ⊆ M ∩ E₁, ∀ D₂ ⊆ M ∩ E₂, (G.cap S r).CutTwo (E₁ \ D₁) →
      (G.cap (G.verts \ S) r').CutTwo (E₂ \ D₂) → (∀ e ∈ C, e ∈ D₁ ↔ e ∈ D₂) →
      Saves G M w (∑ e ∈ D₁, w e + ∑ e ∈ D₂ \ C, w e) := by
    intro D₁ s1 D₂ s2 c1 c2 ht
    have k1 : ∀ e ∈ E₁, e ∈ D₂ → e ∈ D₁ := fun e he h =>
      (ht e (hinter e he (mem_inter.1 (s2 h)).2)).2 h
    have k2 : ∀ e ∈ E₂, e ∈ D₁ → e ∈ D₂ := fun e he h =>
      (ht e (hinter e (mem_inter.1 (s1 h)).2 he)).1 h
    refine ⟨D₁ ∪ D₂, union_subset (s1.trans inter_subset_left) (s2.trans inter_subset_left),
      cutTwo_splice hrS hr' h3 sdiff_subset ?_ ?_, ?_⟩
    · convert c1 using 1
      ext e; simp only [mem_inter, mem_sdiff, mem_union]
      have := k1 e; have := @cap_edges_subset _ _ _ _ G S r e
      tauto
    · convert c2 using 1
      ext e; simp only [mem_inter, mem_sdiff, mem_union]
      have := k2 e; have := @cap_edges_subset _ _ _ _ G (G.verts \ S) r' e
      tauto
    · have : D₁ ∪ D₂ = D₁ ∪ (D₂ \ C) := by
        ext e; simp only [mem_union, mem_sdiff]
        have := ht e; tauto
      rw [this, sum_union]
      refine disjoint_left.2 fun e a b => ?_
      rw [mem_sdiff] at b
      exact b.2 (hinter e (mem_inter.1 (s1 a)).2 (mem_inter.1 (s2 b.1)).2)
  -- valid deletions on the second side
  let 𝒟 : Finset (Finset E) := (M ∩ E₂).powerset.filter fun D =>
    (G.cap (G.verts \ S) r').CutTwo (E₂ \ D)
  have h𝒟 : ∀ D, D ∈ 𝒟 ↔ D ⊆ M ∩ E₂ ∧ (G.cap (G.verts \ S) r').CutTwo (E₂ \ D) := by
    intro D; simp [𝒟]
  have hdown : ∀ D ∈ 𝒟, ∀ D' ⊆ D, D' ∈ 𝒟 := fun D hD D' h => by
    rw [h𝒟] at hD ⊢
    exact ⟨h.trans hD.1, hD.2.mono (sdiff_subset_sdiff le_rfl h)⟩
  have hsing : ∀ c ∈ C ∩ M, ({c} : Finset E) ∈ 𝒟 := fun c hc => by
    rw [mem_inter] at hc
    exact (h𝒟 _).2 ⟨singleton_subset_iff.2 (mem_inter.2 ⟨hc.2, hCe2 hc.1⟩),
      cutTwo_sdiff_singleton hcub2.conn c⟩
  have hempty : ∅ ∈ 𝒟 := by
    refine (h𝒟 _).2 ⟨empty_subset _, fun S h1 h2 h3 => ?_⟩
    rw [sdiff_empty]; exact le_trans (by norm_num) (hcub2.conn S h1 h2 h3)
  let val : Finset E → ℚ := fun D => ∑ e ∈ D \ C, w e
  obtain ⟨D₀, hD₀, hmax₀⟩ := exists_max_image 𝒟 val ⟨_, hempty⟩
  have hex : ∀ c, ∃ Dc, c ∈ C ∩ M → Dc ∈ 𝒟 ∧ c ∈ Dc ∧ ∀ D ∈ 𝒟, c ∈ D → val D ≤ val Dc := by
    intro c
    by_cases hc : c ∈ C ∩ M
    · obtain ⟨Dc, a, b⟩ := exists_max_image (𝒟.filter (c ∈ ·)) val
        ⟨{c}, mem_filter.2 ⟨hsing c hc, mem_singleton_self c⟩⟩
      rw [mem_filter] at a
      exact ⟨Dc, fun _ => ⟨a.1, a.2, fun D h h' => b D (mem_filter.2 ⟨h, h'⟩)⟩⟩
    · exact ⟨∅, fun h => absurd h hc⟩
  choose Dc hDc using hex
  set v₀ := val D₀ with hv₀
  set φ : E → ℚ := fun c => val (Dc c) with hφ
  have hφle : ∀ c ∈ C ∩ M, φ c ≤ v₀ := fun c hc => hmax₀ _ (hDc c hc).1
  have trace2 : ∀ D ∈ 𝒟, (D ∩ C).card ≤ 1 := fun D hD => by
    have := trace_card_le (S := G.verts \ S) hrS' ⟨r, mem_sdiff.2 ⟨hr, hrS⟩⟩ (by rw [hC', h3])
      ((h𝒟 D).1 hD).2
    rwa [hC'] at this
  have sumC : ∀ ψ : E → ℚ, ∑ e ∈ M ∩ E₂, ψ e = ∑ e ∈ (M ∩ E₂) \ C, ψ e + ∑ e ∈ C ∩ M, ψ e := by
    intro ψ
    rw [← sum_sdiff (s₁ := C ∩ M) (s₂ := M ∩ E₂) fun e he => by
      rw [mem_inter] at he; exact mem_inter.2 ⟨he.2, hCe2 he.1⟩]
    congr 2
    ext e; simp only [mem_sdiff, mem_inter]; tauto
  -- the second side bounds `v₀`
  have low : ∑ e ∈ (M ∩ E₂) \ C, ρ e * w e + ∑ c ∈ C ∩ M, ρ c * (v₀ - φ c) ≤ v₀ := by
    obtain ⟨D, d1, d2, d3⟩ := h2 (fun e => if e ∈ C then v₀ - φ e else w e) fun e he => by
      rw [mem_inter] at he
      split_ifs with h
      · exact sub_nonneg.2 (hφle e (mem_inter.2 ⟨h, he.1⟩))
      · exact hw e he.1
    have hD : D ∈ 𝒟 := (h𝒟 D).2 ⟨d1, d2⟩
    have e1 : ∑ e ∈ M ∩ E₂, ρ e * (if e ∈ C then v₀ - φ e else w e) =
        ∑ e ∈ (M ∩ E₂) \ C, ρ e * w e + ∑ c ∈ C ∩ M, ρ c * (v₀ - φ c) := by
      rw [sumC]
      congr 1
      · exact sum_congr rfl fun e he => by rw [ite_eq_right (mem_sdiff.1 he).2]
      · exact sum_congr rfl fun e he => by rw [ite_eq_left (mem_inter.1 he).1]
    rw [e1] at d3
    refine d3.trans ?_
    rw [← sum_sdiff (s₁ := D ∩ C) (s₂ := D) inter_subset_left, sdiff_inter_self_left]
    have e2 : ∑ e ∈ D \ C, (if e ∈ C then v₀ - φ e else w e) = val D :=
      sum_congr rfl fun e he => by rw [ite_eq_right (mem_sdiff.1 he).2]
    rw [e2]
    rcases Nat.lt_or_ge (D ∩ C).card 1 with h | h
    · rw [card_eq_zero.1 (by omega : (D ∩ C).card = 0), sum_empty, add_zero]
      exact hmax₀ D hD
    · obtain ⟨c, hc⟩ := card_eq_one.1 (le_antisymm (trace2 D hD) h)
      have hm : c ∈ D ∩ C := by rw [hc]; simp
      rw [mem_inter] at hm
      have hcM : c ∈ C ∩ M := mem_inter.2 ⟨hm.2, (mem_inter.1 (d1 hm.1)).1⟩
      rw [hc, sum_singleton, ite_eq_left hm.2]
      have := (hDc c hcM).2.2 D hD hm.1
      simp only [hφ]; linarith
  -- the first side with corrected port prices
  obtain ⟨D₁, d1, d2, d3⟩ := h1 (fun e => if e ∈ C then max 0 (w e + φ e - v₀) else w e)
    fun e he => by
      split_ifs
      · exact le_max_left _ _
      · exact hw e (mem_inter.1 he).1
  have t1 : (D₁ ∩ C).card ≤ 1 := trace_card_le hrS ⟨r', hr'⟩ h3 d2
  have up : ∑ e ∈ M ∩ E₁, ρ e * w e - ∑ c ∈ C ∩ M, ρ c * (v₀ - φ c) ≤
      ∑ e ∈ M ∩ E₁, ρ e * (if e ∈ C then max 0 (w e + φ e - v₀) else w e) := by
    have : ∑ c ∈ C ∩ M, ρ c * (v₀ - φ c) =
        ∑ e ∈ M ∩ E₁, if e ∈ C then ρ e * (v₀ - φ e) else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext e; simp only [mem_inter, mem_filter]; have := @hCe1 e; tauto
    rw [this, ← sum_sub_distrib]
    refine sum_le_sum fun e he => ?_
    split_ifs
    · rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hρ e (mem_inter.1 he).1)
      have := le_max_right 0 (w e + φ e - v₀)
      linarith
    · simp
  have total : ∑ e ∈ M, ρ e * w e =
      ∑ e ∈ M ∩ E₁, ρ e * w e + ∑ e ∈ (M ∩ E₂) \ C, ρ e * w e := by
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext e; simp only [mem_union, mem_inter, mem_sdiff]
      have := fun h => hunion e (hM h); have := @hCe1 e; tauto
    · refine disjoint_left.2 fun e a b => ?_
      rw [mem_sdiff, mem_inter] at b
      exact b.2 (hinter e (mem_inter.1 a).2 b.1.2)
  have goal_le : ∑ e ∈ M, ρ e * w e ≤
      (∑ e ∈ D₁, if e ∈ C then max 0 (w e + φ e - v₀) else w e) + v₀ := by linarith
  have hD₀C : (D₀ \ C) \ C = D₀ \ C := by ext; simp
  have h0 : D₀ \ C ∈ 𝒟 := hdown _ hD₀ _ sdiff_subset
  -- omit no port
  have fin0 : (∑ e ∈ D₁, if e ∈ C then max 0 (w e + φ e - v₀) else w e) ≤ ∑ e ∈ D₁ \ C, w e →
      Saves G M w (∑ e ∈ M, ρ e * w e) := by
    intro h
    refine (glue (D₁ \ C) (sdiff_subset.trans d1) (D₀ \ C) ((h𝒟 _).1 h0).1
      (d2.mono (sdiff_subset_sdiff le_rfl sdiff_subset)) ((h𝒟 _).1 h0).2
      fun e he => by simp [he]).mono ?_
    rw [hD₀C]
    exact goal_le.trans (by simp only [hv₀, val] at h ⊢; linarith)
  have split1 : (∑ e ∈ D₁, if e ∈ C then max 0 (w e + φ e - v₀) else w e) = ∑ e ∈ D₁ \ C, w e +
      ∑ e ∈ D₁ ∩ C, max 0 (w e + φ e - v₀) := by
    rw [← sum_sdiff (s₁ := D₁ ∩ C) (s₂ := D₁) inter_subset_left, sdiff_inter_self_left]
    congr 1
    · exact sum_congr rfl fun e he => by rw [ite_eq_right (mem_sdiff.1 he).2]
    · exact sum_congr rfl fun e he => by rw [ite_eq_left (mem_inter.1 he).2]
  rcases Nat.lt_or_ge (D₁ ∩ C).card 1 with h | h
  · refine fin0 ?_
    rw [split1, card_eq_zero.1 (by omega : (D₁ ∩ C).card = 0), sum_empty, add_zero]
  · obtain ⟨c, hc⟩ := card_eq_one.1 (le_antisymm t1 h)
    have hm : c ∈ D₁ ∩ C := by rw [hc]; simp
    rw [mem_inter] at hm
    have hcM : c ∈ C ∩ M := mem_inter.2 ⟨hm.2, (mem_inter.1 (d1 hm.1)).1⟩
    rw [hc, sum_singleton] at split1
    rcases le_total (w c + φ c - v₀) 0 with hneg | hpos
    · refine fin0 ?_
      rw [split1, max_eq_left hneg, add_zero]
    · obtain ⟨g1, g2, -⟩ := hDc c hcM
      have hDcC : Dc c ∩ C = {c} := by
        refine eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨g2, hm.2⟩, fun f hf => ?_⟩
        exact card_le_one.1 (trace2 _ g1) f hf c (mem_inter.2 ⟨g2, hm.2⟩)
      refine (glue D₁ d1 (Dc c) ((h𝒟 _).1 g1).1 d2 ((h𝒟 _).1 g1).2 fun e he => ?_).mono ?_
      · have a1 : e ∈ D₁ ∩ C ↔ e ∈ ({c} : Finset E) := by rw [hc]
        have a2 : e ∈ Dc c ∩ C ↔ e ∈ ({c} : Finset E) := by rw [hDcC]
        simp only [mem_inter, he, and_true] at a1 a2
        rw [a1, a2]
      · have a3 : ∑ e ∈ D₁, w e = ∑ e ∈ D₁ \ C, w e + w c := by
          rw [← sum_sdiff (s₁ := D₁ ∩ C) (s₂ := D₁) inter_subset_left, sdiff_inter_self_left, hc,
            sum_singleton]
        rw [split1, max_eq_right hpos] at goal_le
        rw [a3]
        simp only [hφ, val] at goal_le ⊢
        linarith

end CrownJewels
