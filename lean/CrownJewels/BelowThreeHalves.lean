module

public import CrownJewels.WeightedAtom
public import CrownJewels.Duality
public import CrownJewels.HalfIntegral

/-!
# Rounding half-integral points at 126/85, below 3/2

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

`half_integral_rounding_126_85`: for every feasible half-integral point `x` of the cut relaxation and
every cost `c ≥ 0` there is a spanning 2-edge-connected edge set `H` that contains all edges with
`x = 1`, uses only the support of `x`, and costs at most
`c(U) + (63/85) c(M) ≤ (126/85) c·x`, where `U` and `M` are the edges with `x = 1` and `x = 1/2`.
`half_integral_domination_126_85` is the law form, with inclusion probability exactly `63/85`.

The reduction follows `Split.lean` and `HalfIntegral.lean`, with prices in place of laws. The proof
uses no assumption on degrees, parity, extremality or nesting.
-/

@[expose] public section

namespace CrownJewels

open Finset Multigraph

/-- **Three-edge-connected inputs of any degrees.** If every 3-edge cut contains a free edge, some
deletion of paid labels saves `22/85` of the total price. -/
theorem threeEdgeConnected_rate : ∀ (n : ℕ) {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (M : Finset E), ∑ u ∈ G.verts, ((G.cut G.edges {u}).card - 3) = n →
    2 ≤ G.verts.card → G.Loopless → G.ThreeEdgeConnected → M ⊆ G.edges →
    (∀ S ⊆ G.verts, S.Nonempty → S ≠ G.verts → (G.cut G.edges S).card = 3 →
      ¬ G.cut G.edges S ⊆ M) →
    HasRate G M fun _ => qRate := by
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
    have hrate : HasRate G' (M.map Function.Embedding.some) fun _ => qRate := by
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
    -- pull the deletion back
    intro w hw
    obtain ⟨D, b1, b2, b3⟩ := hrate (fun o => o.elim 0 w) fun o ho => by
      obtain ⟨f, hf, rfl⟩ := mem_map.1 ho
      exact hw f hf
    refine ⟨eraseNone D, fun f hf => by simpa using b1 (mem_eraseNone.1 hf),
      fun S hS hne hnv => ?_, ?_⟩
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
      have hF : G'.edges \ D = insertNone (G.edges \ eraseNone D) := by
        ext f
        rcases f with - | f
        · have : none ∉ D := fun h => hMs none (b1 h) rfl
          simp [hG', split, this]
        · simp [hG', split]
      rw [hF, hG', split_cut_same (by rw [m1, m2]), card_map] at this
      have ho : old S' = S := by ext w; rw [hold, m1]
      rwa [ho] at this
    · have hD : D = (eraseNone D).map Function.Embedding.some := by
        ext f
        rcases f with - | f
        · have : none ∉ D := fun h => hMs none (b1 h) rfl
          simp [this]
        · simp
      rw [hD, sum_map, sum_map] at b3
      exact b3
  · -- the cubic case
    push Not at hbig
    have hcub : ∀ u ∈ G.verts, (G.cut G.edges {u}).card = 3 := fun u hu => by
      have := hdeg u hu; have := hbig u hu; omega
    obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < G.verts.card)
    refine rate_balanced h2 ⟨hl, hcub, h3⟩ hM ⟨w, hw, w, hw, fun u hu => ?_,
      fun S hS hS3 hSM => ?_⟩
    · exact absurd hu.2 (hfree _ (hsing u hu.1).1 (singleton_nonempty u) (hsing u hu.1).2
        (hcub u hu.1))
    · exact absurd hSM (hfree S hS.1 hS.proper.1 hS.proper.2 hS3)

/-- **Undoing a contraction.** Let `u = st` lie in a 2-edge cut `W` whose two edges both belong to
`F`. If `F` is 2-edge-connected after contracting `u`, it is 2-edge-connected in `G`. -/
theorem cutTwo_of_contract {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E}
    {W : Finset V} (hW : W ⊆ G.verts) (hW2 : (G.cut G.edges W).card = 2) {u : E}
    (hu : u ∈ G.cut G.edges W) {s t : V} (hj : G.Joins u s t) (hsW : s ∈ W) (htW : t ∉ W)
    (hs : s ∈ G.verts) (hst : s ≠ t) {F : Finset E} (hFE : F ⊆ G.edges) (hFW : G.cut G.edges W ⊆ F)
    (hc : (G.contract s t hs hst).CutTwo (F ∩ (G.contract s t hs hst).edges)) : G.CutTwo F := by
  -- shores that do not separate `s` from `t`
  have same : ∀ S ⊆ G.verts, S.Nonempty → S ≠ G.verts → (s ∈ S ↔ t ∈ S) →
      2 ≤ (G.cut F S).card := by
    intro S hS hne hnv hsame
    rw [← contract_cut (hs := hs) (hst := hst) hsame hFE]
    refine hc _ (erase_subset_erase t hS) ?_ fun h => hnv ?_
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
      exact ⟨hFW hu, by tauto⟩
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
      · -- `S = W`: both edges of the 2-edge cut are kept
        have : S = W := Subset.antisymm (sdiff_eq_empty_iff_subset.1 p2)
          (sdiff_eq_empty_iff_subset.1 p1)
        rw [this, ← hW2]
        exact card_le_card fun f hf => mem_cut.2 ⟨hFW hf, (mem_cut.1 hf).2⟩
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

/-- **Half-integral rate.** Every loopless multigraph with a free/paid partition that satisfies the
half-integral cut condition has, for all nonnegative prices, a deletion of paid labels that saves
`22/85` of the total. -/
theorem halfFeasible_rate {V E : Type} [DecidableEq V] [DecidableEq E] :
    ∀ (n : ℕ) (G : Multigraph V E) (M : Finset E), G.verts.card = n → 1 ≤ n → G.Loopless →
    M ⊆ G.edges → HalfFeasible G M → HasRate G M fun _ => qRate := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G M hn h1 hl hM hfeas
  by_cases hone : n = 1
  · -- a single vertex carries no edges
    obtain ⟨w₀, hw₀⟩ := card_eq_one.1 (hn.trans hone)
    intro w hw
    refine ⟨M, le_rfl, fun S hS hne hnv => ?_, ?_⟩
    · exfalso
      rw [hw₀] at hS hnv
      exact hnv ((subset_singleton_iff.1 hS).resolve_left hne.ne_empty)
    · rw [← mul_sum]
      have := sum_nonneg hw
      simp only [qRate]; linarith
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
    have hrate : HasRate G' (M ∩ G'.edges) fun _ => qRate := by
      refine ih (n - 1) (by omega) G' _ (by omega) (by omega) (fun e he => (mem_filter.1 he).2)
        inter_subset_right fun T hT hTne hTv => ?_
      obtain ⟨S, h2, h3, h4, h5, rfl⟩ := hshore T hT hTne hTv
      have e1 : G'.edges \ (M ∩ G'.edges) = (G.edges \ M) ∩ G'.edges := by
        ext e; simp only [mem_sdiff, mem_inter]; have := @hE' e; tauto
      rw [e1, hG', contract_cut h5 sdiff_subset, contract_cut h5 hM]
      exact hfeas S h2 h3 h4
    -- the discarded paid labels are always omitted
    intro w hw
    obtain ⟨D, b1, b2, b3⟩ := hrate w fun e he => hw e (mem_inter.1 he).1
    refine ⟨D ∪ (M \ G'.edges), union_subset (b1.trans inter_subset_left) sdiff_subset, ?_, ?_⟩
    · refine cutTwo_of_contract hW hW2' hu hj hsW htW hs hst sdiff_subset (fun e he => ?_) ?_
      · refine mem_sdiff.2 ⟨(mem_cut.1 he).1, fun h => ?_⟩
        rcases mem_union.1 h with h | h
        exacts [hfree e he (mem_inter.1 (b1 h)).1, hfree e he (mem_sdiff.1 h).1]
      · rw [← hG']
        convert b2 using 1
        ext e; simp only [mem_sdiff, mem_inter, mem_union]; have := @hE' e; tauto
    · rw [sum_union (disjoint_left.2 fun e he he' =>
        (mem_sdiff.1 he').2 (mem_inter.1 (b1 he)).2)]
      have h5 : ∑ e ∈ M, qRate * w e =
          ∑ e ∈ M ∩ G'.edges, qRate * w e + ∑ e ∈ M \ G'.edges, qRate * w e := by
        rw [← sum_sdiff (s₁ := M ∩ G'.edges) (s₂ := M) inter_subset_left, sdiff_inter_self_left,
          add_comm]
      have h6 : ∑ e ∈ M \ G'.edges, qRate * w e ≤ ∑ e ∈ M \ G'.edges, w e := by
        refine sum_le_sum fun e he => ?_
        have := hw e (mem_sdiff.1 he).1
        simp only [qRate]; linarith
      linarith
  · -- 3-edge-connected
    push Not at hcut
    refine threeEdgeConnected_rate _ G M rfl (by omega) hl (fun S h2 h3 h4 => hcut S h2 h3 h4) hM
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

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- The support of `x` as a multigraph. -/
def support (G : Multigraph V E) (x : E → ℚ) : Multigraph V E :=
  ⟨G.verts, G.edges.filter (x · ≠ 0), G.src, G.tgt,
    fun e he => G.src_mem e (mem_filter.1 he).1, fun e he => G.tgt_mem e (mem_filter.1 he).1⟩

/-- The support of a feasible half-integral point satisfies the half-integral cut condition, with
the edges of value `1/2` as paid labels. -/
theorem HalfIntegralPoint.halfFeasible {G : Multigraph V E} {x : E → ℚ}
    (hx : HalfIntegralPoint G x) : HalfFeasible (support G x) (G.edges.filter (x · = 1 / 2)) := by
  intro S h1 h2 h3
  have h4 := hx.cut S h1 h2 h3
  have h5 : ∑ e ∈ G.cut G.edges S, x e =
      (((support G x).cut ((support G x).edges \ G.edges.filter (x · = 1 / 2)) S).card : ℚ) +
        ((support G x).cut (G.edges.filter (x · = 1 / 2)) S).card / 2 := by
    have hc : ∀ e, (support G x).Crosses S e ↔ G.Crosses S e := fun e => Iff.rfl
    have k1 : (support G x).cut ((support G x).edges \ G.edges.filter (x · = 1 / 2)) S =
        (G.cut G.edges S).filter (x · = 1) := by
      ext e
      simp only [mem_cut, mem_sdiff, mem_filter, support]
      constructor
      · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
        exact ⟨⟨a1, a4⟩, by rcases hx.half e a1 with h | h | h <;> tauto⟩
      · rintro ⟨⟨a1, a4⟩, a2⟩
        exact ⟨⟨⟨a1, by rw [a2]; norm_num⟩, by rw [a2]; norm_num⟩, a4⟩
    have k2 : (support G x).cut (G.edges.filter (x · = 1 / 2)) S =
        (G.cut G.edges S).filter (x · = 1 / 2) := by
      ext e
      simp only [mem_cut, mem_filter, hc]
      tauto
    rw [k1, k2, card_filter, card_filter]
    push_cast
    rw [sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    rcases hx.half e (mem_cut.1 he).1 with h | h | h <;> rw [h] <;> norm_num
  rw [h5] at h4
  have : (4 : ℚ) ≤ ((2 * ((support G x).cut ((support G x).edges \
      G.edges.filter (x · = 1 / 2)) S).card +
        ((support G x).cut (G.edges.filter (x · = 1 / 2)) S).card : ℕ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast this

/-- The rate statement for a feasible half-integral point. -/
theorem half_integral_rate (G : Multigraph V E) (hV : G.verts.Nonempty) (hl : G.Loopless)
    (x : E → ℚ) (hx : HalfIntegralPoint G x) :
    HasRate (support G x) (G.edges.filter (x · = 1 / 2)) fun _ => qRate := by
  refine halfFeasible_rate _ (support G x) _ rfl hV.card_pos
    (fun e he => hl e (mem_filter.1 he).1) (fun e he => ?_) hx.halfFeasible
  rw [mem_filter] at he
  exact mem_filter.2 ⟨he.1, by rw [he.2]; norm_num⟩

/-- **Universal rounding at `126/85 < 3/2`.** Let `x` be a feasible half-integral point of the cut
relaxation on a loopless multigraph, and `c ≥ 0` a cost. There is a spanning 2-edge-connected edge
set `H` that uses each label at most once, contains every edge with `x = 1`, uses only edges with
`x ≠ 0`, and satisfies `c(H) ≤ c(U) + (63/85) c(M) ≤ (126/85) c·x`. -/
theorem half_integral_rounding_126_85 (G : Multigraph V E) (hV : G.verts.Nonempty)
    (hl : G.Loopless) (x : E → ℚ) (hx : HalfIntegralPoint G x) (c : E → ℚ)
    (hc : ∀ e ∈ G.edges, 0 ≤ c e) :
    ∃ H ⊆ G.edges, G.TwoEdgeConnected H ∧ (∀ e ∈ G.edges, x e = 1 → e ∈ H) ∧
      (∀ e ∈ H, x e ≠ 0) ∧
      ∑ e ∈ H, c e ≤ ∑ e ∈ G.edges with x e = 1, c e +
        63 / 85 * ∑ e ∈ G.edges with x e = 1 / 2, c e ∧
      ∑ e ∈ G.edges with x e = 1, c e + 63 / 85 * ∑ e ∈ G.edges with x e = 1 / 2, c e ≤
        126 / 85 * ∑ e ∈ G.edges, c e * x e := by
  obtain ⟨D, d1, d2, d3⟩ := half_integral_rate G hV hl x hx c fun e he => hc e (mem_filter.1 he).1
  rw [← mul_sum] at d3
  have hsub : (support G x).edges \ D ⊆ G.edges := sdiff_subset.trans (filter_subset _ _)
  have hDS : D ⊆ (support G x).edges := fun e he => by
    have := mem_filter.1 (d1 he)
    exact mem_filter.2 ⟨this.1, by rw [this.2]; norm_num⟩
  have hsupp : ∑ e ∈ (support G x).edges, c e =
      ∑ e ∈ G.edges with x e = 1, c e + ∑ e ∈ G.edges with x e = 1 / 2, c e := by
    simp only [support, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    rcases hx.half e he with h | h | h <;> rw [h] <;> norm_num
  have hcx : ∑ e ∈ G.edges, c e * x e =
      ∑ e ∈ G.edges with x e = 1, c e + 1 / 2 * ∑ e ∈ G.edges with x e = 1 / 2, c e := by
    simp only [sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    rcases hx.half e he with h | h | h <;> rw [h] <;> norm_num
    ring
  refine ⟨(support G x).edges \ D, hsub, (twoEdgeConnected_iff_cutTwo hsub).2 d2, fun e he hxe => ?_,
    fun e he => (mem_filter.1 (mem_sdiff.1 he).1).2, ?_, ?_⟩
  · refine mem_sdiff.2 ⟨mem_filter.2 ⟨he, by rw [hxe]; norm_num⟩, fun h => ?_⟩
    have := (mem_filter.1 (d1 h)).2
    rw [hxe] at this; norm_num at this
  · have := sum_sdiff (f := c) hDS
    simp only [qRate] at d3
    linarith
  · have hU : 0 ≤ ∑ e ∈ G.edges with x e = 1, c e :=
      sum_nonneg fun e he => hc e (mem_filter.1 he).1
    rw [hcx]; linarith

/-- The factor is below `3/2`, by exactly `3/170`. -/
theorem factor_lt_three_halves : (126 / 85 : ℚ) < 3 / 2 ∧ (3 / 2 - 126 / 85 : ℚ) = 3 / 170 := by
  norm_num

/-- The cost form with the single factor `126/85`. -/
theorem half_integral_rounding_126_85' (G : Multigraph V E) (hV : G.verts.Nonempty)
    (hl : G.Loopless) (x : E → ℚ) (hx : HalfIntegralPoint G x) (c : E → ℚ)
    (hc : ∀ e ∈ G.edges, 0 ≤ c e) :
    ∃ H ⊆ G.edges, G.TwoEdgeConnected H ∧ ∑ e ∈ H, c e ≤ 126 / 85 * ∑ e ∈ G.edges, c e * x e := by
  obtain ⟨H, h1, h2, -, -, h3, h4⟩ := half_integral_rounding_126_85 G hV hl x hx c hc
  exact ⟨H, h1, h2, h3.trans h4⟩

/-- **The law form.** There is a probability law `w` on edge sets `F ⊆ E`, each spanning,
2-edge-connected and contained in the support of `x`, such that every edge with `x = 1` is always used
and every edge with `x = 1/2` is used with probability exactly `63/85`. -/
theorem half_integral_domination_126_85 (G : Multigraph V E) (hV : G.verts.Nonempty)
    (hl : G.Loopless) (x : E → ℚ) (hx : HalfIntegralPoint G x) :
    ∃ w : Finset E → ℚ, (∀ F, 0 ≤ w F) ∧ (∑ F ∈ G.edges.powerset, w F = 1) ∧
      (∀ F ∈ G.edges.powerset, w F ≠ 0 → G.TwoEdgeConnected F ∧ ∀ e ∈ F, x e ≠ 0) ∧
      (∀ e ∈ G.edges, x e = 1 → ∑ F ∈ G.edges.powerset with e ∈ F, w F = 1) ∧
      (∀ e ∈ G.edges, x e = 1 / 2 → ∑ F ∈ G.edges.powerset with e ∈ F, w F = 63 / 85) := by
  obtain ⟨Ω, i, p, D, a1, a2, a3, a4⟩ := (half_integral_rate G hV hl x hx).hasLaw qRate_pos.le
  -- push the law forward to edge sets
  set Φ : Ω → Finset E := fun ω => (support G x).edges \ D ω with hΦ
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
    have : e ∈ Φ ω := mem_sdiff.2 ⟨mem_filter.2 ⟨he, by rw [hxe]; norm_num⟩, fun h => by
      have := (mem_filter.1 ((a3 ω hω).1 h)).2
      rw [hxe] at this; norm_num at this⟩
    rw [ite_eq_left this]
  · refine (push (fun F => e ∈ F) inferInstance).trans ?_
    have h1 := a4 e (mem_filter.2 ⟨he, hxe⟩)
    have heS : e ∈ (support G x).edges := mem_filter.2 ⟨he, by rw [hxe]; norm_num⟩
    have h2 : (∑ ω, if e ∈ Φ ω then p ω else 0) + (∑ ω, if e ∈ D ω then p ω else 0) = 1 := by
      rw [← a2, ← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      have : e ∈ Φ ω ↔ e ∉ D ω := by simp only [hΦ, mem_sdiff, heS, true_and]
      by_cases h : e ∈ D ω <;> simp [this, h]
    simp only [qRate] at h1
    linarith

/-! ### The bounded-cost consequence -/

/-- The algebra behind the bounded-cost corollary: the two bounds cross at
`g = 44 L / (126 M + 85)`. -/
theorem min_bound_126_85 {L g M : ℚ} (hM : 0 ≤ M) :
    min (2 * L - g) (126 / 85 * (L + M * g)) ≤ (2 - 44 / (126 * M + 85)) * L := by
  have h : (0 : ℚ) < 126 * M + 85 := by linarith
  have key : (2 - 44 / (126 * M + 85)) * L = 2 * L - 44 * L / (126 * M + 85) := by ring
  rw [key]
  rcases le_total (44 * L / (126 * M + 85)) g with hg | hg
  · exact (min_le_left _ _).trans (by linarith)
  · refine (min_le_right _ _).trans ?_
    have h1 : M * g ≤ M * (44 * L / (126 * M + 85)) := mul_le_mul_of_nonneg_left hg hM
    have h2 : 126 / 85 * (L + M * (44 * L / (126 * M + 85))) =
        2 * L - 44 * L / (126 * M + 85) := by
      field_simp; ring
    linarith

/-- The bound is attained at `g = 44 L / (126 M + 85)`, so the algebra cannot be improved. -/
theorem min_bound_126_85_sharp {L M : ℚ} (hM : 0 ≤ M) :
    min (2 * L - 44 * L / (126 * M + 85)) (126 / 85 * (L + M * (44 * L / (126 * M + 85)))) =
      (2 - 44 / (126 * M + 85)) * L := by
  have h : (0 : ℚ) < 126 * M + 85 := by linarith
  have h2 : 126 / 85 * (L + M * (44 * L / (126 * M + 85))) =
      2 * L - 44 * L / (126 * M + 85) := by
    field_simp; ring
  rw [h2, min_self]; ring

/-- **Conditional bounded-cost corollary.** Suppose that for one gain `g` there are both a spanning
2-edge-connected set of cost at most `2L - g` and a feasible half-integral point of cost at most
`L + M g`. (These are the two estimates quoted from Hommelsheim and Kollenberg; they are hypotheses
here.) Then some spanning 2-edge-connected set costs at most `(2 - 44/(126M + 85)) L`. -/
theorem bounded_cost_corollary_126_85 (G : Multigraph V E) (hV : G.verts.Nonempty)
    (hl : G.Loopless) (c : E → ℚ) (hc : ∀ e ∈ G.edges, 0 ≤ c e) {L g M : ℚ} (hM : 0 ≤ M)
    (h₁ : ∃ F ⊆ G.edges, G.TwoEdgeConnected F ∧ ∑ e ∈ F, c e ≤ 2 * L - g)
    (h₂ : ∃ x, HalfIntegralPoint G x ∧ ∑ e ∈ G.edges, c e * x e ≤ L + M * g) :
    ∃ F ⊆ G.edges, G.TwoEdgeConnected F ∧ ∑ e ∈ F, c e ≤ (2 - 44 / (126 * M + 85)) * L := by
  obtain ⟨F₁, a1, a2, a3⟩ := h₁
  obtain ⟨x, hx, hcx⟩ := h₂
  obtain ⟨F₂, b1, b2, b3⟩ := half_integral_rounding_126_85' G hV hl x hx c hc
  rcases min_le_iff.1 (min_bound_126_85 (L := L) (g := g) hM) with h | h
  · exact ⟨F₁, a1, a2, a3.trans h⟩
  · exact ⟨F₂, b1, b2, by linarith⟩

/-- At `M = 2` the bound is `630/337`, and at `M = 1` it is `378/211`. -/
theorem bound_126_85_values : (2 - 44 / (126 * 2 + 85) : ℚ) = 630 / 337 ∧
    (2 - 44 / (126 * 1 + 85) : ℚ) = 378 / 211 := by norm_num

/-- The new bound is strictly better than `2 - 1/(3M + 2)` for every `M ≥ 0`. -/
theorem bound_126_85_lt {M : ℚ} (hM : 0 ≤ M) :
    2 - 44 / (126 * M + 85) < 2 - 1 / (3 * M + 2) := by
  have h1 : (0 : ℚ) < 3 * M + 2 := by linarith
  have h2 : (0 : ℚ) < 126 * M + 85 := by linarith
  have : 1 / (3 * M + 2) < 44 / (126 * M + 85) := by
    rw [div_lt_div_iff₀ h1 h2]; linarith
  linarith

/-- The three tiers of the weighted atom theorem all occur on `K₄`: paid sets with no, exactly one
and exactly two uncovered vertices. -/
theorem K4_tiers : defects K4 {0} = ∅ ∧ defects K4 {0, 2, 4} = {0} ∧
    defects K4 {0, 2, 3, 4, 5} = {0, 1} := by decide +kernel

end CrownJewels
