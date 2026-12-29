module

public import CrownJewels.Price
public import Mathlib.Order.CountableDenseLinearOrder

/-!
# From prices back to laws, over the rationals

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

`exists_dominating` is the finite separation statement behind the passage from prices to laws. It is
proved by eliminating one coordinate at a time, so all probabilities stay rational. With it,
`HasRate.hasLaw` turns a price bound at a constant rate `q` into a law that omits every paid label
with probability exactly `q`.
-/

@[expose] public section

namespace CrownJewels

open Finset Multigraph

/-- A set of rate vectors that is closed under convex combinations of two of its members. -/
def MixClosed {E : Type*} (C : (E → ℚ) → Prop) : Prop :=
  ∀ ρ₁ ρ₂, C ρ₁ → C ρ₂ → ∀ t : ℚ, 0 ≤ t → t ≤ 1 → C fun e => t * ρ₁ e + (1 - t) * ρ₂ e

/-- **Finite separation.** If for every nonnegative price vector some `u i` is worth at least `ρ`,
then some convex combination of the `u i` is at least `ρ` in every coordinate of `M`. -/
theorem exists_dominating {E : Type*} [DecidableEq E] (ρ : E → ℚ) (M : Finset E) :
    ∀ (C : (E → ℚ) → Prop), MixClosed C → ∀ (ι : Type) [Fintype ι] (u : ι → E → ℚ), (∀ i, C (u i)) →
      (∀ w : E → ℚ, (∀ e ∈ M, 0 ≤ w e) → ∃ i, 0 ≤ ∑ e ∈ M, w e * (u i e - ρ e)) →
      ∃ ρ', C ρ' ∧ ∀ e ∈ M, ρ e ≤ ρ' e := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    intro C _ ι _ u hu h
    obtain ⟨i, -⟩ := h (fun _ => 0) (by simp)
    exact ⟨u i, hu i, by simp⟩
  | insert a M ha ih =>
    intro C hC ι _ u hu h
    set d : ι → ℚ := fun i => u i a - ρ a with hd
    -- eliminate the coordinate `a`
    let t : ι → ι → ℚ := fun i j => -d j / (d i - d j)
    have ht : ∀ i j, 0 ≤ d i → d j < 0 → 0 ≤ t i j ∧ t i j ≤ 1 ∧
        t i j * (d i - d j) = -d j := by
      intro i j hi hj
      have hpos : 0 < d i - d j := by linarith
      exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith),
        div_mul_cancel₀ _ hpos.ne'⟩
    let ι' := {i // 0 ≤ d i} ⊕ ({i // 0 ≤ d i} × {i // d i < 0})
    let u' : ι' → E → ℚ := Sum.elim (fun i => u i)
      fun p e => t p.1 p.2 * u p.1 e + (1 - t p.1 p.2) * u p.2 e
    have hC' : MixClosed fun ρ' : E → ℚ => C ρ' ∧ ρ a ≤ ρ' a := by
      intro ρ₁ ρ₂ h1 h2 s h0 h1'
      refine ⟨hC _ _ h1.1 h2.1 s h0 h1', ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h1.2 h0,
        mul_le_mul_of_nonneg_left h2.2 (by linarith : 0 ≤ 1 - s)]
    have hu' : ∀ k, C (u' k) ∧ ρ a ≤ u' k a := by
      rintro (⟨i, hi⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
      · refine ⟨hu i, ?_⟩
        change ρ a ≤ u i a
        linarith [show 0 ≤ u i a - ρ a from hi]
      · obtain ⟨h0, h1, h2⟩ := ht i j hi hj
        refine ⟨hC _ _ (hu i) (hu j) _ h0 h1, ?_⟩
        change ρ a ≤ t i j * u i a + (1 - t i j) * u j a
        simp only [hd] at h2
        linarith
    by_cases hnew : ∀ w : E → ℚ, (∀ e ∈ M, 0 ≤ w e) → ∃ k, 0 ≤ ∑ e ∈ M, w e * (u' k e - ρ e)
    · obtain ⟨ρ', ⟨h1, h2⟩, h3⟩ := ih _ hC' ι' u' hu' hnew
      refine ⟨ρ', h1, fun e he => ?_⟩
      rcases mem_insert.1 he with rfl | he
      exacts [h2, h3 e he]
    -- otherwise a price for `a` can be found that contradicts the hypothesis
    exfalso
    push Not at hnew
    obtain ⟨w, hw, hneg⟩ := hnew
    set s : ι → ℚ := fun i => ∑ e ∈ M, w e * (u i e - ρ e) with hs
    have s1 : ∀ i, 0 ≤ d i → s i < 0 := fun i hi => hneg (Sum.inl ⟨i, hi⟩)
    have s2 : ∀ i j, 0 ≤ d i → d j < 0 → t i j * s i + (1 - t i j) * s j < 0 := by
      intro i j hi hj
      have := hneg (Sum.inr ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
      refine lt_of_eq_of_lt ?_ this
      simp only [hs, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      change _ = w e * (t i j * u i e + (1 - t i j) * u j e - ρ e)
      ring
    obtain ⟨m, hm1, hm2⟩ := Order.exists_between_finsets
      (insert 0 ((univ.filter fun j => d j < 0).image fun j => s j / (-d j)))
      ((univ.filter fun i => 0 < d i).image fun i => -s i / d i) (by
        intro p hp q hq
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
        have hi' : 0 < d i := (mem_filter.1 hi).2
        rcases mem_insert.1 hp with rfl | hp
        · exact div_pos (by linarith [s1 i hi'.le]) hi'
        · obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
          have hj' : d j < 0 := (mem_filter.1 hj).2
          rw [div_lt_div_iff₀ (by linarith) hi']
          obtain ⟨-, -, h3⟩ := ht i j hi'.le hj'
          have h4 := mul_lt_mul_of_pos_right (s2 i j hi'.le hj') (by linarith : 0 < d i - d j)
          have h5 : (t i j * s i + (1 - t i j) * s j) * (d i - d j) =
              (t i j * (d i - d j)) * s i + ((d i - d j) - t i j * (d i - d j)) * s j := by ring
          rw [h5, h3] at h4
          linarith)
    have hm0 : 0 < m := hm1 0 (mem_insert_self _ _)
    obtain ⟨i, hi⟩ := h (fun e => if e = a then m else w e) fun e he => by
      split_ifs with hea
      · exact hm0.le
      · exact hw e ((mem_insert.1 he).resolve_left hea)
    rw [sum_insert ha, ite_eq_left rfl] at hi
    have hrest : ∑ e ∈ M, (if e = a then m else w e) * (u i e - ρ e) = s i :=
      sum_congr rfl fun e he => by rw [ite_eq_right fun h' : e = a => ha (h' ▸ he)]
    rw [hrest] at hi
    change 0 ≤ m * d i + s i at hi
    rcases lt_trichotomy (d i) 0 with hi0 | hi0 | hi0
    · have := hm1 (s i / (-d i)) (mem_insert_of_mem (mem_image.2 ⟨i, by simp [hi0], rfl⟩))
      rw [div_lt_iff₀ (by linarith)] at this
      linarith
    · rw [hi0] at hi
      have := s1 i hi0.ge
      linarith
    · have := hm2 (-s i / d i) (mem_image.2 ⟨i, by simp [hi0], rfl⟩)
      rw [lt_div_iff₀ hi0] at this
      linarith

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {M : Finset E}

/-- **Prices to laws.** A price bound at the constant rate `q ≥ 0` gives a law that keeps every free
label and omits every paid label with probability exactly `q`. -/
theorem HasRate.hasLaw {q : ℚ} (hq : 0 ≤ q) (h : HasRate G M fun _ => q) : HasLaw G M fun _ => q := by
  classical
  let 𝒟 : Finset (Finset E) := M.powerset.filter fun D => G.CutTwo (G.edges \ D)
  have h𝒟 : ∀ D, D ∈ 𝒟 ↔ D ⊆ M ∧ G.CutTwo (G.edges \ D) := fun D => by simp [𝒟]
  let D : Fin 𝒟.card → Finset E := fun i => (𝒟.equivFin.symm i : Finset E)
  have hD : ∀ i, D i ⊆ M ∧ G.CutTwo (G.edges \ D i) := fun i =>
    (h𝒟 _).1 (𝒟.equivFin.symm i).2
  obtain ⟨ρ, h1, h2⟩ := exists_dominating (fun _ => q) M (HasLaw G M)
    (fun ρ₁ ρ₂ a b t t0 t1 => a.mix b t0 t1) (Fin 𝒟.card)
    (fun i e => if e ∈ D i then 1 else 0) (fun i => HasLaw.single (hD i).1 (hD i).2) (by
      intro w hw
      obtain ⟨X, x1, x2, x3⟩ := h w hw
      refine ⟨𝒟.equivFin ⟨X, (h𝒟 X).2 ⟨x1, x2⟩⟩, ?_⟩
      have hX : D (𝒟.equivFin ⟨X, (h𝒟 X).2 ⟨x1, x2⟩⟩) = X := by simp [D]
      rw [hX]
      have : ∑ e ∈ M, w e * ((if e ∈ X then 1 else 0) - q) = ∑ e ∈ X, w e - ∑ e ∈ M, q * w e := by
        rw [← inter_eq_right.2 x1, ← filter_mem_eq_inter, sum_filter, ← sum_sub_distrib]
        refine sum_congr rfl fun e he => ?_
        by_cases heX : e ∈ X <;> simp [heX, he] <;> ring
      rw [this]; linarith)
  exact h1.pad hq h2

/-- At a constant rate, laws and price bounds are equivalent. -/
theorem hasLaw_iff_hasRate {q : ℚ} (hq : 0 ≤ q) :
    HasLaw G M (fun _ => q) ↔ HasRate G M fun _ => q :=
  ⟨HasLaw.hasRate, HasRate.hasLaw hq⟩

end CrownJewels
