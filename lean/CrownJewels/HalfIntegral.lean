module

public import CrownJewels.Split

/-!
# The 3/2 theorem for half-integral points of the 2-edge-connected subgraph cut relaxation

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

Let `x` be a point with values in `{0, 1/2, 1}` on the edges of a loopless multigraph and suppose
that every proper nonempty cut has `x`-value at least `2`. `half_integral_domination` gives a
probability law on spanning 2-edge-connected edge sets that contains every edge with `x = 1`,
contains every edge with `x = 1/2` with probability exactly `3/4`, and never uses an edge with
`x = 0`. Each edge label is used at most once. `half_integral_rounding` is the cost form with factor
`3/2`. No assumption is made on degrees, parity, extremality or nesting.
-/

@[expose] public section

namespace CrownJewels

open Finset Multigraph

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Contract the vertex `t` into `s` and discard the loops. -/
def contract (G : Multigraph V E) (s t : V) (hs : s ∈ G.verts) (hst : s ≠ t) : Multigraph V E where
  verts := G.verts.erase t
  edges := G.edges.filter fun e =>
    (if G.src e = t then s else G.src e) ≠ (if G.tgt e = t then s else G.tgt e)
  src e := if G.src e = t then s else G.src e
  tgt e := if G.tgt e = t then s else G.tgt e
  src_mem e he := by
    rw [mem_filter] at he
    split_ifs with h
    · exact mem_erase.2 ⟨hst, hs⟩
    · exact mem_erase.2 ⟨h, G.src_mem e he.1⟩
  tgt_mem e he := by
    rw [mem_filter] at he
    split_ifs with h
    · exact mem_erase.2 ⟨hst, hs⟩
    · exact mem_erase.2 ⟨h, G.tgt_mem e he.1⟩

variable {G : Multigraph V E} {s t : V} {hs : s ∈ G.verts} {hst : s ≠ t}

/-- Shores that do not separate `s` from `t` have the same cut after contraction. -/
theorem contract_cut {S : Finset V} (h : s ∈ S ↔ t ∈ S) {F : Finset E} (hF : F ⊆ G.edges) :
    (G.contract s t hs hst).cut (F ∩ (G.contract s t hs hst).edges) (S.erase t) = G.cut F S := by
  have k : ∀ w, ((if w = t then s else w) ∈ S.erase t ↔ w ∈ S) := by
    intro w; split_ifs with h1
    · rw [h1, mem_erase, h]; simp [hst]
    · simp [h1]
  ext e
  simp only [mem_cut, mem_inter]
  have hc : (G.contract s t hs hst).Crosses (S.erase t) e ↔ G.Crosses S e := by
    simp only [Crosses, contract, k]
  rw [hc]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, mem_filter.2 ⟨hF h1, fun h3 => ?_⟩⟩, h2⟩
    apply h2
    rw [← k (G.src e), ← k (G.tgt e), h3]

end Multigraph

/-- The half-integral cut condition for a free/paid partition: every proper nonempty cut has
`2·(free edges) + (paid edges) ≥ 4`. -/
def HalfFeasible {V E : Type*} [DecidableEq V] [DecidableEq E] (G : Multigraph V E)
    (M : Finset E) : Prop :=
  ∀ S ⊆ G.verts, S.Nonempty → S ≠ G.verts →
    4 ≤ 2 * (G.cut (G.edges \ M) S).card + (G.cut M S).card

theorem card_cut_split {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E}
    {M : Finset E} (hM : M ⊆ G.edges) (S : Finset V) :
    (G.cut G.edges S).card = (G.cut (G.edges \ M) S).card + (G.cut M S).card := by
  rw [card_cut_eq_sum, card_cut_eq_sum, card_cut_eq_sum, sum_sdiff hM]

/-- **Half-integral law.** Every loopless multigraph with a free/paid partition that satisfies the
half-integral cut condition has a law on spanning 2-edge-connected subgraphs that keeps every free
label and omits every paid label with probability exactly `1/4`. -/
theorem halfFeasible_law {V E : Type} [DecidableEq V] [DecidableEq E] :
    ∀ (n : ℕ) (G : Multigraph V E) (M : Finset E), G.verts.card = n → 1 ≤ n → G.Loopless →
    M ⊆ G.edges → HalfFeasible G M → HasLaw G M fun _ => 1 / 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G M hn h1 hl hM hfeas
  by_cases hone : n = 1
  · -- a single vertex carries no edges
    obtain ⟨w, hw⟩ := card_eq_one.1 (hn.trans hone)
    refine (HasLaw.single (D := M) le_rfl fun S hS hne hnv => ?_).pad (by norm_num) fun e he => ?_
    · exfalso
      rw [hw] at hS hnv
      exact hnv ((subset_singleton_iff.1 hS).resolve_left hne.ne_empty)
    · simp [he]; norm_num
  by_cases hcut : ∃ W ⊆ G.verts, W.Nonempty ∧ W ≠ G.verts ∧ (G.cut G.edges W).card ≤ 2
  · -- a 2-edge cut consists of two free edges; contract one of them
    obtain ⟨W, hW, hWne, hWv, hW2⟩ := hcut
    have hf := hfeas W hW hWne hWv
    have hsplit := card_cut_split hM W
    have hW2' : (G.cut G.edges W).card = 2 := by omega
    have hWM : G.cut M W = ∅ := card_eq_zero.1 (by omega)
    have hfree : ∀ e ∈ G.cut G.edges W, e ∉ M := fun e he heM => by
      have : e ∈ G.cut M W := mem_cut.2 ⟨heM, (mem_cut.1 he).2⟩
      simp [hWM] at this
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (G.cut G.edges W).card)
    have huE := (mem_cut.1 hu).1
    -- name the ends of `u` so that `s ∈ W` and `t ∉ W`
    obtain ⟨s, t, hj, hsW, htW⟩ : ∃ s t, G.Joins u s t ∧ s ∈ W ∧ t ∉ W := by
      have := (mem_cut.1 hu).2
      simp only [Crosses] at this
      by_cases h : G.src u ∈ W
      · exact ⟨_, _, joins_src_tgt u, h, by tauto⟩
      · exact ⟨_, _, (joins_src_tgt u).symm, by tauto, h⟩
    obtain ⟨hs, ht⟩ := hj.mem huE
    have hst : s ≠ t := fun h => htW (h ▸ hsW)
    set G' := G.contract s t hs hst with hG'
    have hE' : G'.edges ⊆ G.edges := filter_subset _ _
    have hcard : G'.verts.card + 1 = G.verts.card := card_erase_add_one ht
    -- shores of the contraction, with `t` put next to `s`
    have hshore : ∀ T ⊆ G'.verts, T.Nonempty → T ≠ G'.verts → ∃ S ⊆ G.verts, S.Nonempty ∧
        S ≠ G.verts ∧ (s ∈ S ↔ t ∈ S) ∧ S.erase t = T := by
      intro T hT hTne hTv
      have htT : t ∉ T := fun h => (mem_erase.1 (hT h)).1 rfl
      refine ⟨if s ∈ T then insert t T else T, ?_, ?_, ?_, ?_, ?_⟩
      · split_ifs
        · exact insert_subset ht (hT.trans (erase_subset _ _))
        · exact hT.trans (erase_subset _ _)
      · split_ifs
        exacts [insert_nonempty _ _, hTne]
      · intro h
        apply hTv
        change T = G.verts.erase t
        rw [← h]
        split_ifs with h' <;> simp [htT]
      · split_ifs with h' <;> simp [h', htT]
      · split_ifs <;> simp [htT]
    have hlaw : HasLaw G' (M ∩ G'.edges) fun _ => 1 / 4 := by
      refine ih (n - 1) (by omega) G' _ (by omega) (by omega) (fun e he => (mem_filter.1 he).2)
        inter_subset_right fun T hT hTne hTv => ?_
      obtain ⟨S, h2, h3, h4, h5, rfl⟩ := hshore T hT hTne hTv
      have e1 : G'.edges \ (M ∩ G'.edges) = (G.edges \ M) ∩ G'.edges := by
        ext e; simp only [mem_sdiff, mem_inter]; have := @hE' e; tauto
      rw [e1, hG', contract_cut h5 sdiff_subset, contract_cut h5 hM]
      exact hfeas S h2 h3 h4
    -- the discarded paid labels are always omitted, then padded back
    obtain ⟨Ω, i, p, D, a1, a2, a3, a4⟩ := hlaw
    have hlift : HasLaw G M fun e => if e ∈ G'.edges then 1 / 4 else 1 := by
      refine ⟨Ω, i, p, fun ω => D ω ∪ (M \ G'.edges), a1, a2, fun ω hω => ?_, fun e he => ?_⟩
      · obtain ⟨b1, b2⟩ := a3 ω hω
        refine ⟨union_subset (b1.trans inter_subset_left) sdiff_subset, ?_⟩
        set F := G.edges \ (D ω ∪ (M \ G'.edges)) with hF
        have hFE : F ⊆ G.edges := sdiff_subset
        have hFM : ∀ e ∈ G.edges, e ∉ M → e ∈ F := fun e he heM => by
          refine mem_sdiff.2 ⟨he, fun h => ?_⟩
          rcases mem_union.1 h with h | h
          exacts [heM (mem_inter.1 (b1 h)).1, heM (mem_sdiff.1 h).1]
        have hF' : F ∩ G'.edges = G'.edges \ D ω := by
          ext e; simp only [hF, mem_sdiff, mem_inter, mem_union]; have := @hE' e; tauto
        -- shores that do not separate `s` from `t`
        have same : ∀ S ⊆ G.verts, S.Nonempty → S ≠ G.verts → (s ∈ S ↔ t ∈ S) →
            2 ≤ (G.cut F S).card := by
          intro S hS hne hnv hsame
          rw [← contract_cut (hs := hs) (hst := hst) hsame hFE, ← hG', hF']
          refine b2 _ (erase_subset_erase t hS) ?_ fun h => hnv ?_
          · by_cases hsS : s ∈ S
            · exact ⟨s, mem_erase.2 ⟨hst, hsS⟩⟩
            · obtain ⟨w, hw⟩ := hne
              exact ⟨w, mem_erase.2 ⟨fun h => hsS (hsame.2 (h ▸ hw)), hw⟩⟩
          · refine Subset.antisymm hS fun w hw => ?_
            have hsS : s ∈ S := by
              have : s ∈ S.erase t := by rw [h]; exact mem_erase.2 ⟨hst, hs⟩
              exact mem_of_mem_erase this
            by_cases hwt : w = t
            · exact hwt ▸ hsame.1 hsS
            · have : w ∈ S.erase t := by rw [h]; exact mem_erase.2 ⟨hwt, hw⟩
              exact mem_of_mem_erase this
        -- shores with `s` inside and `t` outside
        have sep : ∀ S ⊆ G.verts, s ∈ S → t ∉ S → 2 ≤ (G.cut F S).card := by
          intro S hS hsS htS
          have huF : u ∈ G.cut F S := by
            rw [mem_cut, hj.crosses]
            exact ⟨hFM u huE (hfree u hu), by tauto⟩
          -- a region away from `s, t` inside or outside `W` has an edge that does not cross `W`
          have away : ∀ P ⊆ G.verts, P.Nonempty → s ∉ P → t ∉ P →
              ∃ f ∈ G.cut F P, ¬ G.Crosses W f := by
            intro P hP hPne hsP htP
            have h2 := same P hP hPne (fun h => hsP (h ▸ hs)) (by tauto)
            by_contra hcon
            push Not at hcon
            have hsub : G.cut F P ⊆ (G.cut G.edges W).erase u := fun f hf => by
              refine mem_erase.2 ⟨?_, mem_cut.2 ⟨hFE (mem_cut.1 hf).1, hcon f hf⟩⟩
              rintro rfl
              exact (hj.crosses _).1 (mem_cut.1 hf).2 (by tauto)
            have := card_le_card hsub
            rw [card_erase_of_mem hu] at this
            omega
          have finish : ∀ f ∈ G.cut F S, f ≠ u → 2 ≤ (G.cut F S).card := fun f hf hne =>
            one_lt_card.2 ⟨f, hf, u, huF, hne⟩
          have hWu : G.Crosses W u := (mem_cut.1 hu).2
          rcases (W \ S).eq_empty_or_nonempty with p1 | p1
          · rcases (S \ W).eq_empty_or_nonempty with p2 | p2
            · -- `S = W`: both edges of the 2-edge cut are free
              have : S = W := Subset.antisymm (sdiff_eq_empty_iff_subset.1 p2)
                (sdiff_eq_empty_iff_subset.1 p1)
              rw [this, ← hW2']
              exact card_le_card fun f hf =>
                mem_cut.2 ⟨hFM f (mem_cut.1 hf).1 (hfree f hf), (mem_cut.1 hf).2⟩
            · obtain ⟨f, hf, hfW⟩ := away (S \ W) (sdiff_subset.trans hS) p2 (by simp [hsW])
                (by simp [htS])
              refine finish f (mem_cut.2 ⟨(mem_cut.1 hf).1, ?_⟩) fun h => hfW (h ▸ hWu)
              have h3 := (mem_cut.1 hf).2
              simp only [Crosses, mem_sdiff] at h3 hfW ⊢
              tauto
          · obtain ⟨f, hf, hfW⟩ := away (W \ S) (sdiff_subset.trans hW) p1 (by simp [hsS])
              (by simp [htW])
            refine finish f (mem_cut.2 ⟨(mem_cut.1 hf).1, ?_⟩) fun h => hfW (h ▸ hWu)
            have h3 := (mem_cut.1 hf).2
            simp only [Crosses, mem_sdiff] at h3 hfW ⊢
            tauto
        intro S hS hne hnv
        by_cases hsS : s ∈ S <;> by_cases htS : t ∈ S
        · exact same S hS hne hnv (by tauto)
        · exact sep S hS hsS htS
        · rw [← cut_compl hFE]
          exact sep _ sdiff_subset (mem_sdiff.2 ⟨hs, hsS⟩) (by simp [htS])
        · exact same S hS hne hnv (by tauto)
      · by_cases heE : e ∈ G'.edges
        · simp only [heE, ite_true]
          refine Eq.trans (sum_congr rfl fun ω _ => ?_) (a4 e (mem_inter.2 ⟨he, heE⟩))
          have : e ∈ D ω ∪ (M \ G'.edges) ↔ e ∈ D ω := by simp [heE]
          simp only [this]
        · simp only [heE, ite_false]
          rw [← a2]
          refine sum_congr rfl fun ω _ => ?_
          rw [ite_eq_left (mem_union_right _ (mem_sdiff.2 ⟨he, heE⟩))]
    exact hlift.pad (by norm_num) fun e _ => by split_ifs <;> norm_num
  · -- 3-edge-connected
    push Not at hcut
    refine threeEdgeConnected_law _ G M rfl (by omega) hl (fun S h2 h3 h4 => hcut S h2 h3 h4) hM
      fun S h2 h3 h4 h5 h6 => ?_
    have hf := hfeas S h2 h3 h4
    have hsplit := card_cut_split hM S
    have : G.cut (G.edges \ M) S = ∅ := by
      ext e
      simp only [mem_cut, mem_sdiff, notMem_empty, iff_false]
      rintro ⟨⟨h7, h8⟩, h9⟩
      exact h8 (h6 (mem_cut.2 ⟨h7, h9⟩))
    rw [this, card_empty] at hf hsplit
    omega

/-- A feasible half-integral point of the cut relaxation for spanning 2-edge-connected subgraphs:
values in `{0, 1/2, 1}`, and every proper nonempty cut has value at least `2`. -/
structure HalfIntegralPoint {V E : Type} [DecidableEq V] [DecidableEq E] (G : Multigraph V E)
    (x : E → ℚ) : Prop where
  half : ∀ e ∈ G.edges, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1
  cut : ∀ S ⊆ G.verts, S.Nonempty → S ≠ G.verts → 2 ≤ ∑ e ∈ G.cut G.edges S, x e

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- **Half-integral 2-ECSS at 3/2.** Let `x` be a feasible half-integral point on a loopless multigraph.
There is a probability law `w` on edge sets `F ⊆ E`, each spanning, 2-edge-connected and contained
in the support of `x`, such that every edge with `x = 1` is always used and every edge with
`x = 1/2` is used with probability exactly `3/4`. An edge set uses each label at most once. -/
theorem half_integral_domination (G : Multigraph V E) (hV : G.verts.Nonempty) (hl : G.Loopless)
    (x : E → ℚ) (hx : HalfIntegralPoint G x) :
    ∃ w : Finset E → ℚ, (∀ F, 0 ≤ w F) ∧ (∑ F ∈ G.edges.powerset, w F = 1) ∧
      (∀ F ∈ G.edges.powerset, w F ≠ 0 → G.TwoEdgeConnected F ∧ ∀ e ∈ F, x e ≠ 0) ∧
      (∀ e ∈ G.edges, x e = 1 → ∑ F ∈ G.edges.powerset with e ∈ F, w F = 1) ∧
      (∀ e ∈ G.edges, x e = 1 / 2 → ∑ F ∈ G.edges.powerset with e ∈ F, w F = 3 / 4) := by
  -- the support graph and its paid labels
  let G₀ : Multigraph V E := ⟨G.verts, G.edges.filter (x · ≠ 0), G.src, G.tgt,
    fun e he => G.src_mem e (mem_filter.1 he).1, fun e he => G.tgt_mem e (mem_filter.1 he).1⟩
  set M := G.edges.filter (x · = 1 / 2) with hMdef
  have hM : M ⊆ G₀.edges := fun e he => by
    rw [hMdef, mem_filter] at he
    exact mem_filter.2 ⟨he.1, by rw [he.2]; norm_num⟩
  have hfeas : HalfFeasible G₀ M := by
    intro S h1 h2 h3
    have h4 := hx.cut S h1 h2 h3
    have h5 : ∑ e ∈ G.cut G.edges S, x e =
        ((G₀.cut (G₀.edges \ M) S).card : ℚ) + (G₀.cut M S).card / 2 := by
      have k1 : G₀.cut (G₀.edges \ M) S = (G.cut G.edges S).filter (x · = 1) := by
        ext e
        simp only [mem_cut, mem_sdiff, mem_filter, hMdef, G₀]
        have hc : G₀.Crosses S e ↔ G.Crosses S e := Iff.rfl
        constructor
        · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
          exact ⟨⟨a1, a4⟩, by rcases hx.half e a1 with h | h | h <;> tauto⟩
        · rintro ⟨⟨a1, a4⟩, a2⟩
          exact ⟨⟨⟨a1, by rw [a2]; norm_num⟩, by rw [a2]; norm_num⟩, a4⟩
      have k2 : G₀.cut M S = (G.cut G.edges S).filter (x · = 1 / 2) := by
        ext e
        simp only [mem_cut, mem_filter, hMdef]
        have hc : G₀.Crosses S e ↔ G.Crosses S e := Iff.rfl
        rw [hc]; tauto
      rw [k1, k2, card_filter, card_filter]
      push_cast
      rw [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun e he => ?_
      rcases hx.half e (mem_cut.1 he).1 with h | h | h <;> rw [h] <;> norm_num
    rw [h5] at h4
    have : (4 : ℚ) ≤ ((2 * (G₀.cut (G₀.edges \ M) S).card + (G₀.cut M S).card : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨Ω, i, p, D, a1, a2, a3, a4⟩ := halfFeasible_law _ G₀ M rfl hV.card_pos
    (fun e he => hl e (mem_filter.1 he).1) hM hfeas
  -- push the law forward to edge sets
  set Φ : Ω → Finset E := fun ω => G₀.edges \ D ω with hΦ
  have hΦ' : ∀ ω, Φ ω ∈ G.edges.powerset := fun ω =>
    mem_powerset.2 (sdiff_subset.trans (filter_subset _ _))
  have push : ∀ P : Finset E → Prop, ∀ _ : DecidablePred P,
      ∑ F ∈ G.edges.powerset with P F, (∑ ω, if Φ ω = F then p ω else 0) =
        ∑ ω, if P (Φ ω) then p ω else 0 := by
    intro P _
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_ite_eq]
    simp only [mem_filter, hΦ' ω, true_and]
  refine ⟨fun F => ∑ ω, if Φ ω = F then p ω else 0, fun F => ?_, ?_, fun F _ hF => ?_,
    fun e he hxe => ?_, fun e he hxe => ?_⟩
  · exact sum_nonneg fun ω _ => by split_ifs; exacts [a1 ω, le_rfl]
  · have := push (fun _ => True) inferInstance
    simpa [a2] using this
  · obtain ⟨ω, -, hω⟩ := exists_ne_zero_of_sum_ne_zero hF
    split_ifs at hω with h
    · subst h
      refine ⟨(twoEdgeConnected_iff_cutTwo (mem_powerset.1 (hΦ' ω))).2 (a3 ω hω).2, fun e he => ?_⟩
      exact (mem_filter.1 (mem_sdiff.1 he).1).2
    · exact absurd rfl hω
  · refine (push (fun F => e ∈ F) inferInstance).trans ?_
    rw [← a2]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hω : p ω = 0
    · simp [hω]
    have hDM := (a3 ω hω).1
    have : e ∈ Φ ω := mem_sdiff.2 ⟨mem_filter.2 ⟨he, by rw [hxe]; norm_num⟩, fun h => by
      have := (mem_filter.1 (hDM h)).2
      rw [hxe] at this; norm_num at this⟩
    rw [ite_eq_left this]
  · refine (push (fun F => e ∈ F) inferInstance).trans ?_
    have heM : e ∈ M := mem_filter.2 ⟨he, hxe⟩
    have h1 := a4 e heM
    have h2 : (∑ ω, if e ∈ Φ ω then p ω else 0) + (∑ ω, if e ∈ D ω then p ω else 0) = 1 := by
      rw [← a2, ← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      have : e ∈ Φ ω ↔ e ∉ D ω := by simp only [hΦ, mem_sdiff, hM heM, true_and]
      by_cases h : e ∈ D ω <;> simp [this, h]
    linarith

/-- **The 3/2 rounding theorem.** For every cost `c ≥ 0` and every feasible half-integral point `x`
there is a spanning 2-edge-connected edge set `F`, using each edge label at most once and only edges
of the support of `x`, with `c(F) ≤ (3/2) c·x`. -/
theorem half_integral_rounding (G : Multigraph V E) (hV : G.verts.Nonempty) (hl : G.Loopless)
    (x : E → ℚ) (hx : HalfIntegralPoint G x) (c : E → ℚ) (hc : ∀ e ∈ G.edges, 0 ≤ c e) :
    ∃ F ⊆ G.edges, G.TwoEdgeConnected F ∧ (∀ e ∈ F, x e ≠ 0) ∧
      ∑ e ∈ F, c e ≤ 3 / 2 * ∑ e ∈ G.edges, c e * x e := by
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := half_integral_domination G hV hl x hx
  have hexp : ∑ F ∈ G.edges.powerset, w F * ∑ e ∈ F, c e
      ≤ 3 / 2 * ∑ e ∈ G.edges, c e * x e := by
    have h1 : ∑ F ∈ G.edges.powerset, w F * ∑ e ∈ F, c e =
        ∑ e ∈ G.edges, c e * ∑ F ∈ G.edges.powerset with e ∈ F, w F := by
      have : ∀ F ∈ G.edges.powerset, w F * ∑ e ∈ F, c e =
          ∑ e ∈ G.edges, if e ∈ F then c e * w F else 0 := by
        intro F hF
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hF), mul_sum]
        exact sum_congr rfl fun e _ => mul_comm _ _
      rw [sum_congr rfl this, sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_filter, mul_sum]
      exact sum_congr rfl fun F _ => by split_ifs <;> simp
    rw [h1, mul_sum]
    refine sum_le_sum fun e he => ?_
    have hce := hc e he
    rcases hx.half e he with h | h | h
    · have : ∑ F ∈ G.edges.powerset with e ∈ F, w F = 0 := by
        refine sum_eq_zero fun F hF => ?_
        rw [mem_filter] at hF
        by_contra hne
        exact (w3 F hF.1 hne).2 e hF.2 h
      rw [this, h]; simp
    · rw [w5 e he h, h]; linarith
    · rw [w4 e he h, h]; linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨F₀, hF₀, hpos⟩ : ∃ F ∈ G.edges.powerset, 0 < w F := by
    by_contra h
    push Not at h
    have := sum_nonpos h
    rw [w2] at this; norm_num at this
  have hlt : ∑ F ∈ G.edges.powerset, w F * (3 / 2 * ∑ e ∈ G.edges, c e * x e)
      < ∑ F ∈ G.edges.powerset, w F * ∑ e ∈ F, c e := by
    refine sum_lt_sum (fun F hF => ?_) ⟨F₀, hF₀, ?_⟩
    · by_cases hw : w F = 0
      · simp [hw]
      · obtain ⟨h1, h2⟩ := w3 F hF hw
        exact mul_le_mul_of_nonneg_left (hcon F (mem_powerset.1 hF) h1 h2).le (w1 F)
    · obtain ⟨h1, h2⟩ := w3 F₀ hF₀ hpos.ne'
      exact mul_lt_mul_of_pos_left (hcon F₀ (mem_powerset.1 hF₀) h1 h2) hpos
  rw [← sum_mul, w2, one_mul] at hlt
  exact absurd hlt (not_lt.2 hexp)

/-- The exact expected cost in terms of the free set `U` and the paid set `M`:
`c(U) + (3/4) c(M) ≤ (3/2) (c(U) + (1/2) c(M))`. -/
theorem expected_cost_bound {cU cM : ℚ} (hU : 0 ≤ cU) :
    cU + 3 / 4 * cM ≤ 3 / 2 * (cU + 1 / 2 * cM) := by linarith

/-! ### The bounded-cost consequence -/

/-- The algebra behind the bounded-cost corollary: the two bounds cross at `g = L / (3M + 2)`. -/
theorem min_bound {L g M : ℚ} (hM : 0 ≤ M) :
    min (2 * L - g) (3 / 2 * (L + M * g)) ≤ (2 - 1 / (3 * M + 2)) * L := by
  have h : (0 : ℚ) < 3 * M + 2 := by linarith
  have key : (2 - 1 / (3 * M + 2)) * L = 2 * L - L / (3 * M + 2) := by ring
  rw [key]
  rcases le_total (L / (3 * M + 2)) g with hg | hg
  · exact (min_le_left _ _).trans (by linarith)
  · refine (min_le_right _ _).trans ?_
    have h1 : M * g ≤ M * (L / (3 * M + 2)) := mul_le_mul_of_nonneg_left hg hM
    have h2 : 3 / 2 * (L + M * (L / (3 * M + 2))) = 2 * L - L / (3 * M + 2) := by
      field_simp; ring
    linarith

/-- **Conditional bounded-cost corollary.** Suppose that for one gain `g` there are both a spanning
2-edge-connected set of cost at most `2L - g` and a feasible half-integral point of cost at most
`L + M g`. (These are the two estimates quoted from Hommelsheim and Kollenberg; they are hypotheses
here.) Then some spanning 2-edge-connected set costs at most `(2 - 1/(3M + 2)) L`. -/
theorem bounded_cost_corollary (G : Multigraph V E) (hV : G.verts.Nonempty) (hl : G.Loopless)
    (c : E → ℚ) (hc : ∀ e ∈ G.edges, 0 ≤ c e) {L g M : ℚ} (hM : 0 ≤ M)
    (h₁ : ∃ F ⊆ G.edges, G.TwoEdgeConnected F ∧ ∑ e ∈ F, c e ≤ 2 * L - g)
    (h₂ : ∃ x, HalfIntegralPoint G x ∧ ∑ e ∈ G.edges, c e * x e ≤ L + M * g) :
    ∃ F ⊆ G.edges, G.TwoEdgeConnected F ∧ ∑ e ∈ F, c e ≤ (2 - 1 / (3 * M + 2)) * L := by
  obtain ⟨F₁, a1, a2, a3⟩ := h₁
  obtain ⟨x, hx, hcx⟩ := h₂
  obtain ⟨F₂, b1, b2, -, b3⟩ := half_integral_rounding G hV hl x hx c hc
  have hmin := min_bound (L := L) (g := g) hM
  rcases min_le_iff.1 hmin with h | h
  · exact ⟨F₁, a1, a2, a3.trans h⟩
  · exact ⟨F₂, b1, b2, by linarith⟩

/-- At aspect ratio one the bound is `9/5`. -/
theorem bound_at_one : (2 - 1 / (3 * 1 + 2) : ℚ) = 9 / 5 := by norm_num

/-! ### Base graphs -/

/-- Two vertices joined by three parallel edges. -/
def theta : Multigraph (Fin 2) (Fin 3) :=
  ⟨univ, univ, fun _ => 0, fun _ => 1, fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩

/-- The complete graph on four vertices. Labels `0,1`, `2,3` and `4,5` are its three perfect
matchings. -/
def K4 : Multigraph (Fin 4) (Fin 6) :=
  ⟨univ, univ, ![0, 2, 0, 1, 0, 1], ![1, 3, 2, 3, 3, 2], fun _ _ => mem_univ _,
    fun _ _ => mem_univ _⟩

/-- **Base case `n = 2`.** The triple edge has a rate-`1/4` law for every paid set. -/
theorem theta_law (M : Finset (Fin 3)) : HasLaw theta M fun _ => 1 / 4 :=
  law_of_three {0} {1} {2} (by decide +kernel) (by unfold CutTwo; decide +kernel)
    (by unfold CutTwo; decide +kernel) (by unfold CutTwo; decide +kernel) (subset_univ _)

/-- **Base case `n = 4`.** `K₄` has a rate-`1/4` law for every paid set, from its three perfect
matchings. -/
theorem K4_law (M : Finset (Fin 6)) : HasLaw K4 M fun _ => 1 / 4 :=
  law_of_three {0, 1} {2, 3} {4, 5} (by decide +kernel) (by unfold CutTwo; decide +kernel)
    (by unfold CutTwo; decide +kernel) (by unfold CutTwo; decide +kernel) (subset_univ _)

/-- `K₄` and the triple edge are cubic atoms, so the atom theorem is not vacuous on them. -/
theorem K4_cubicAtom : K4.CubicAtom := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    (try simp only [Loopless, ThreeEdgeConnected, Essential]) <;> decide +kernel

theorem theta_cubicAtom : theta.CubicAtom := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    (try simp only [Loopless, ThreeEdgeConnected, Essential]) <;> decide +kernel

/-- The triple edge with values `1, 1/2, 1/2` is a feasible half-integral point, so the main theorem
is not vacuous. -/
theorem theta_point : HalfIntegralPoint theta ![1, 1 / 2, 1 / 2] := by
  constructor
  · decide +kernel
  · decide +kernel

/-- `K₄` with every edge at value `1/2` is **not** feasible, and with every edge at value `1` it is.
This checks the feasibility definition at two points. -/
theorem K4_feasibility : ¬ HalfFeasible K4 univ ∧ HalfFeasible K4 ∅ := by
  unfold HalfFeasible; decide +kernel

end CrownJewels
