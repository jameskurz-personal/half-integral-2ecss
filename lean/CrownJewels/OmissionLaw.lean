module

public import CrownJewels.Multigraph

/-!
# Omission laws: padding, mixing and coupling

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

`HasLaw G M ρ` says that there is a finite probability space of omitted sets `D ⊆ M` such that every
`G.edges \ D` is spanning 2-edge-connected and each paid label `e ∈ M` is omitted with probability
exactly `ρ e`. No free label is ever omitted.
-/

@[expose] public section

namespace CrownJewels

open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- There is a law that omits only labels of `M`, omits `e ∈ M` with probability exactly `ρ e`, and
always leaves a spanning 2-edge-connected subgraph (in cut form). -/
def HasLaw (G : Multigraph V E) (M : Finset E) (ρ : E → ℚ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℚ) (D : Ω → Finset E),
    (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧
    (∀ ω, p ω ≠ 0 → D ω ⊆ M ∧ G.CutTwo (G.edges \ D ω)) ∧
    ∀ e ∈ M, (∑ ω, if e ∈ D ω then p ω else 0) = ρ e

variable {G : Multigraph V E} {M : Finset E}

theorem HasLaw.congr {ρ ρ' : E → ℚ} (h : HasLaw G M ρ) (hρ : ∀ e ∈ M, ρ e = ρ' e) :
    HasLaw G M ρ' := by
  obtain ⟨Ω, i, p, D, h1, h2, h3, h4⟩ := h
  exact ⟨Ω, i, p, D, h1, h2, h3, fun e he => (h4 e he).trans (hρ e he)⟩

/-- A single omitted set. -/
theorem HasLaw.single {D : Finset E} (hD : D ⊆ M) (h : G.CutTwo (G.edges \ D)) :
    HasLaw G M fun e => if e ∈ D then 1 else 0 :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => D, by simp, by simp, fun _ _ => ⟨hD, h⟩, by simp⟩

/-- Convex combinations of two laws. -/
theorem HasLaw.mix {ρ₁ ρ₂ : E → ℚ} (h₁ : HasLaw G M ρ₁) (h₂ : HasLaw G M ρ₂) {t : ℚ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : HasLaw G M fun e => t * ρ₁ e + (1 - t) * ρ₂ e := by
  obtain ⟨Ω₁, i₁, p₁, D₁, a1, a2, a3, a4⟩ := h₁
  obtain ⟨Ω₂, i₂, p₂, D₂, b1, b2, b3, b4⟩ := h₂
  refine ⟨Ω₁ ⊕ Ω₂, inferInstance, Sum.elim (fun ω => t * p₁ ω) (fun ω => (1 - t) * p₂ ω),
    Sum.elim D₁ D₂, ?_, ?_, ?_, ?_⟩
  · rintro (ω | ω)
    · exact mul_nonneg h0 (a1 ω)
    · exact mul_nonneg (by linarith) (b1 ω)
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, a2, b2]; ring
  · rintro (ω | ω) h
    · exact a3 ω (right_ne_zero_of_mul h)
    · exact b3 ω (right_ne_zero_of_mul h)
  · intro e he
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← a4 e he, ← b4 e he,
      Finset.mul_sum, mul_ite, mul_zero]
    rfl

/-- Restore one label on a suitable independent fraction of the outcomes that omit it. -/
theorem HasLaw.pad_one {ρ : E → ℚ} (h : HasLaw G M ρ) (e : E) {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ ρ e) :
    HasLaw G M fun f => if f = e then q else ρ f := by
  by_cases hρ : ρ e = 0
  · refine h.congr fun f _ => ?_
    split_ifs with hf
    · subst hf; linarith
    · rfl
  have hpos : 0 < ρ e := lt_of_le_of_ne (h0.trans h1) (Ne.symm hρ)
  obtain ⟨Ω, i, p, D, a1, a2, a3, a4⟩ := h
  have h' : HasLaw G M fun f => if f = e then 0 else ρ f := by
    refine ⟨Ω, i, p, fun ω => (D ω).erase e, a1, a2, fun ω hω => ?_, fun f hf => ?_⟩
    · obtain ⟨b1, b2⟩ := a3 ω hω
      exact ⟨(erase_subset _ _).trans b1, b2.mono (sdiff_subset_sdiff le_rfl (erase_subset _ _))⟩
    · by_cases hfe : f = e
      · simp [hfe]
      · simp [hfe, a4 f hf]
  have h := HasLaw.mix ⟨Ω, i, p, D, a1, a2, a3, a4⟩ h' (div_nonneg h0 hpos.le)
    ((div_le_one hpos).2 h1)
  refine h.congr fun f _ => ?_
  split_ifs with hf
  · subst hf; field_simp; ring
  · ring

/-- Lower every omission rate to a common value `q`. -/
theorem HasLaw.pad {ρ : E → ℚ} (h : HasLaw G M ρ) {q : ℚ} (h0 : 0 ≤ q) (h1 : ∀ e ∈ M, q ≤ ρ e) :
    HasLaw G M fun _ => q := by
  have key : ∀ A ⊆ M, HasLaw G M fun f => if f ∈ A then q else ρ f := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro _; simpa using h
    | insert a A ha ih =>
      intro hA
      have h2 := (ih ((subset_insert _ _).trans hA)).pad_one a h0
        (by simpa [ha] using h1 a (hA (mem_insert_self _ _)))
      refine h2.congr fun f _ => ?_
      by_cases hf : f = a <;> simp [hf]
  exact (key M le_rfl).congr fun e he => by simp [he]

/-- Couple two finite laws along traces with equal distributions. -/
theorem exists_coupling {Ω₁ Ω₂ T : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq T] (p₁ : Ω₁ → ℚ)
    (p₂ : Ω₂ → ℚ) (τ₁ : Ω₁ → T) (τ₂ : Ω₂ → T) (h₁ : ∀ ω, 0 ≤ p₁ ω) (h₂ : ∀ ω, 0 ≤ p₂ ω)
    (h : ∀ t, (∑ ω, if τ₁ ω = t then p₁ ω else 0) = ∑ ω, if τ₂ ω = t then p₂ ω else 0) :
    ∃ p : Ω₁ → Ω₂ → ℚ, (∀ a b, 0 ≤ p a b) ∧
      (∀ a b, p a b ≠ 0 → p₁ a ≠ 0 ∧ p₂ b ≠ 0 ∧ τ₁ a = τ₂ b) ∧
      (∀ a, ∑ b, p a b = p₁ a) ∧ ∀ b, ∑ a, p a b = p₂ b := by
  set m : T → ℚ := fun t => ∑ ω, if τ₁ ω = t then p₁ ω else 0 with hm
  have hm0 : ∀ t, 0 ≤ m t := fun t => Finset.sum_nonneg fun ω _ => by split_ifs; exacts [h₁ _, le_rfl]
  have h1 : ∀ a, p₁ a ≠ 0 → m (τ₁ a) ≠ 0 := fun a ha => ne_of_gt <|
    Finset.sum_pos' (fun ω _ => by split_ifs; exacts [h₁ _, le_rfl])
      ⟨a, mem_univ _, by simpa using lt_of_le_of_ne (h₁ a) (Ne.symm ha)⟩
  have h2 : ∀ b, p₂ b ≠ 0 → m (τ₂ b) ≠ 0 := fun b hb => by
    rw [hm]; simp only [h]
    exact ne_of_gt (Finset.sum_pos' (fun ω _ => by split_ifs; exacts [h₂ _, le_rfl])
      ⟨b, mem_univ _, by simpa using lt_of_le_of_ne (h₂ b) (Ne.symm hb)⟩)
  refine ⟨fun a b => if τ₁ a = τ₂ b then p₁ a * p₂ b / m (τ₁ a) else 0, fun a b => ?_,
    fun a b hab => ?_, fun a => ?_, fun b => ?_⟩
  · dsimp only; split_ifs
    · exact div_nonneg (mul_nonneg (h₁ a) (h₂ b)) (hm0 _)
    · exact le_rfl
  · dsimp only at hab
    split_ifs at hab with ht
    · refine ⟨fun h => hab (by simp [h]), fun h => hab (by simp [h]), ht⟩
    · exact absurd rfl hab
  · by_cases ha : p₁ a = 0
    · simp [ha]
    · have : ∀ b, (if τ₁ a = τ₂ b then p₁ a * p₂ b / m (τ₁ a) else 0)
          = p₁ a / m (τ₁ a) * (if τ₂ b = τ₁ a then p₂ b else 0) := fun b => by
        by_cases ht : τ₁ a = τ₂ b
        · simp only [ht, ite_eq_left]; ring
        · rw [ite_eq_right ht, ite_eq_right (Ne.symm ht), mul_zero]
      simp only [this, ← Finset.mul_sum, ← h]
      exact div_mul_cancel₀ _ (h1 a ha)
  · by_cases hb : p₂ b = 0
    · simp [hb]
    · have : ∀ a, (if τ₁ a = τ₂ b then p₁ a * p₂ b / m (τ₁ a) else 0)
          = p₂ b / m (τ₂ b) * (if τ₁ a = τ₂ b then p₁ a else 0) := fun a => by
        by_cases ht : τ₁ a = τ₂ b
        · simp only [ht, ite_eq_left]; ring
        · rw [ite_eq_right ht, ite_eq_right ht, mul_zero]
      simp only [this, ← Finset.mul_sum]
      exact div_mul_cancel₀ _ (h2 b hb)

/-- If at most one label of `C` is omitted in each outcome, the law of the trace on `C` is
determined by the omission rates. -/
theorem trace_law {Ω : Type*} [Fintype Ω] (p : Ω → ℚ) (D : Ω → Finset E) (C M : Finset E) (q : ℚ)
    (h1 : ∑ ω, p ω = 1) (hD : ∀ ω, p ω ≠ 0 → D ω ⊆ M) (hC : ∀ ω, p ω ≠ 0 → (D ω ∩ C).card ≤ 1)
    (hq : ∀ e ∈ M, (∑ ω, if e ∈ D ω then p ω else 0) = q) (t : Finset E) :
    (∑ ω, if D ω ∩ C = t then p ω else 0) =
      if t = ∅ then 1 - (C ∩ M).card * q else if ∃ e ∈ C ∩ M, t = {e} then q else 0 := by
  have hs : ∀ e ∈ C ∩ M, (∑ ω, if D ω ∩ C = {e} then p ω else 0) = q := by
    intro e he
    rw [mem_inter] at he
    rw [← hq e he.2]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : p ω = 0
    · simp [hω]
    congr 1
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have : e ∈ D ω ∩ C := by rw [h]; simp
      exact (mem_inter.1 this).1
    · exact (Finset.eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨h, he.1⟩, fun f hf =>
        Finset.card_le_one.1 (hC ω hω) f hf e (mem_inter.2 ⟨h, he.1⟩)⟩)
  split_ifs with ht hte
  · subst ht
    have : ∀ ω, p ω = (if D ω ∩ C = ∅ then p ω else 0)
        + ∑ e ∈ C ∩ M, if D ω ∩ C = {e} then p ω else 0 := by
      intro ω
      by_cases hω : p ω = 0
      · simp [hω]
      rcases Nat.lt_or_ge (D ω ∩ C).card 1 with h | h
      · have h0 : D ω ∩ C = ∅ := card_eq_zero.1 (by omega)
        rw [h0, ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
        intro e _
        rw [ite_eq_right]; exact (singleton_nonempty e).ne_empty.symm
      · obtain ⟨e, he⟩ := card_eq_one.1 (le_antisymm (hC ω hω) h)
        have hm : e ∈ D ω ∩ C := by rw [he]; simp
        rw [mem_inter] at hm
        rw [he, ite_eq_right (singleton_nonempty e).ne_empty, Finset.sum_eq_single e]
        · simp
        · intro f _ hf
          rw [ite_eq_right]; intro h'; exact hf (singleton_injective h').symm
        · intro h'; exact absurd (mem_inter.2 ⟨hm.2, hD ω hω hm.1⟩) h'
    have h2 := h1
    rw [Finset.sum_congr rfl fun ω _ => this ω, Finset.sum_add_distrib, Finset.sum_comm,
      Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  · obtain ⟨e, he, rfl⟩ := hte
    exact hs e he
  · refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with h
    · by_contra hω
      rcases Nat.lt_or_ge (D ω ∩ C).card 1 with h' | h'
      · exact ht (h ▸ card_eq_zero.1 (by omega))
      · obtain ⟨e, he⟩ := card_eq_one.1 (le_antisymm (hC ω hω) h')
        have hm : e ∈ D ω ∩ C := by rw [he]; simp
        rw [mem_inter] at hm
        exact hte ⟨e, mem_inter.2 ⟨hm.2, hD ω hω hm.1⟩, h ▸ he⟩
    · rfl

end CrownJewels
