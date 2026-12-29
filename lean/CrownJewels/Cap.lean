module

public import CrownJewels.OmissionLaw

/-!
# Three-edge cuts: capping and splicing

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

For a shore `S` and a vertex `r` outside `S`, `cap G S r` contracts everything outside `S` to `r`
and discards the loops. `splice` glues laws on the two caps of a 3-edge cut.
-/

@[expose] public section

namespace CrownJewels

open Finset

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Loopless cubic 3-edge-connected multigraphs, with the degree written as a cut. -/
structure Cubic3 (G : Multigraph V E) : Prop where
  loopless : G.Loopless
  cubic : ∀ v ∈ G.verts, (G.cut G.edges {v}).card = 3
  conn : G.ThreeEdgeConnected

/-- Contract the complement of `S` to the vertex `r`. -/
def cap (G : Multigraph V E) (S : Finset V) (r : V) : Multigraph V E where
  verts := insert r S
  edges := G.edges.filter fun e => G.src e ∈ S ∨ G.tgt e ∈ S
  src e := if G.src e ∈ S then G.src e else r
  tgt e := if G.tgt e ∈ S then G.tgt e else r
  src_mem e _ := by split_ifs with h <;> simp [h]
  tgt_mem e _ := by split_ifs with h <;> simp [h]

variable {G : Multigraph V E} {S : Finset V} {r : V}

theorem mem_cap_edges {e : E} : e ∈ (G.cap S r).edges ↔ e ∈ G.edges ∧ (G.src e ∈ S ∨ G.tgt e ∈ S) := by
  simp [cap]

theorem cap_edges_subset : (G.cap S r).edges ⊆ G.edges := filter_subset _ _

/-- The shore of `G` that corresponds to a shore of the cap. -/
def lift (G : Multigraph V E) (S : Finset V) (r : V) (T : Finset V) : Finset V :=
  if r ∈ T then (T ∩ S) ∪ (G.verts \ S) else T ∩ S

theorem mem_lift_of_mem {T : Finset V} {v : V} (hv : v ∈ S) : v ∈ G.lift S r T ↔ v ∈ T := by
  unfold lift; split_ifs <;> simp [hv]

theorem mem_lift_of_notMem {T : Finset V} {v : V} (hv : v ∈ G.verts) (hvS : v ∉ S) :
    v ∈ G.lift S r T ↔ r ∈ T := by
  unfold lift; split_ifs with h <;> simp [hv, hvS, h]

theorem lift_subset (hS : S ⊆ G.verts) (T : Finset V) : G.lift S r T ⊆ G.verts := by
  unfold lift; split_ifs
  · exact union_subset (inter_subset_right.trans hS) sdiff_subset
  · exact inter_subset_right.trans hS

/-- Cuts of the cap are cuts of `G`. -/
theorem cap_cut {F : Finset E} (hF : F ⊆ G.edges) (T : Finset V) :
    (G.cap S r).cut (F ∩ (G.cap S r).edges) T = G.cut F (G.lift S r T) := by
  ext e
  simp only [mem_cut, mem_inter, mem_cap_edges]
  by_cases he : e ∈ F
  swap; · simp [he]
  have h1 := G.src_mem e (hF he)
  have h2 := G.tgt_mem e (hF he)
  simp only [he, hF he, true_and, Crosses, cap]
  by_cases h3 : G.src e ∈ S <;> by_cases h4 : G.tgt e ∈ S <;>
    simp [h3, h4, mem_lift_of_mem, mem_lift_of_notMem, h1, h2]

theorem cap_cut_edges (T : Finset V) :
    (G.cap S r).cut (G.cap S r).edges T = G.cut G.edges (G.lift S r T) := by
  rw [← cap_cut le_rfl, inter_eq_right.2 cap_edges_subset]

theorem lift_nonempty (hSne : (G.verts \ S).Nonempty) {T : Finset V}
    (hT : T ⊆ insert r S) (h : T.Nonempty) : (G.lift S r T).Nonempty := by
  obtain ⟨v, hv⟩ := h
  rcases mem_insert.1 (hT hv) with rfl | hvS
  · obtain ⟨w, hw⟩ := hSne
    rw [mem_sdiff] at hw
    exact ⟨w, (mem_lift_of_notMem hw.1 hw.2).2 hv⟩
  · exact ⟨v, (mem_lift_of_mem hvS).2 hv⟩

theorem lift_ne (hS : S ⊆ G.verts) (hSne : (G.verts \ S).Nonempty) {T : Finset V}
    (hT : T ⊆ insert r S) (h : T ≠ insert r S) : G.lift S r T ≠ G.verts := by
  intro heq
  apply h
  refine Subset.antisymm hT fun v hv => ?_
  rcases mem_insert.1 hv with rfl | hvS
  · obtain ⟨w, hw⟩ := hSne
    rw [mem_sdiff] at hw
    rw [← mem_lift_of_notMem (G := G) (S := S) hw.1 hw.2, heq]; exact hw.1
  · rw [← mem_lift_of_mem (G := G) (r := r) hvS, heq]; exact hS hvS

theorem lift_singleton_mem (hr : r ∉ S) {v : V} (hv : v ∈ S) : G.lift S r {v} = {v} := by
  have : r ≠ v := fun h => hr (h ▸ hv)
  rw [lift, ite_eq_right (by simpa using this), singleton_inter_of_mem hv]

theorem lift_singleton_cap (hr : r ∉ S) : G.lift S r {r} = G.verts \ S := by
  rw [lift, ite_eq_left (by simp), singleton_inter_of_notMem hr, empty_union]

/-- If both sides of a shore of the cap have two vertices, so do both sides of its lift. -/
theorem two_le_lift (hS : S ⊆ G.verts) (h2 : 2 ≤ (G.verts \ S).card) {T : Finset V}
    (hT : T ⊆ insert r S) (h : 2 ≤ T.card) (h' : 2 ≤ (insert r S \ T).card) :
    2 ≤ (G.lift S r T).card ∧ 2 ≤ (G.verts \ G.lift S r T).card := by
  by_cases hrT : r ∈ T
  · constructor
    · refine h2.trans (card_le_card fun v hv => ?_)
      rw [mem_sdiff] at hv
      exact (mem_lift_of_notMem hv.1 hv.2).2 hrT
    · refine h'.trans (card_le_card fun v hv => ?_)
      rw [mem_sdiff] at hv ⊢
      have hvS : v ∈ S := (mem_insert.1 hv.1).resolve_left fun h => hv.2 (h ▸ hrT)
      exact ⟨hS hvS, fun h => hv.2 ((mem_lift_of_mem hvS).1 h)⟩
  · constructor
    · refine h.trans (card_le_card fun v hv => ?_)
      have hvS : v ∈ S := (mem_insert.1 (hT hv)).resolve_left fun h => hrT (h ▸ hv)
      exact (mem_lift_of_mem hvS).2 hv
    · refine h2.trans (card_le_card fun v hv => ?_)
      rw [mem_sdiff] at hv ⊢
      exact ⟨hv.1, fun h => hrT ((mem_lift_of_notMem hv.1 hv.2).1 h)⟩

/-- A cap of a 3-edge cut is again cubic and 3-edge-connected. -/
theorem Cubic3.cap (hG : G.Cubic3) (hS : S ⊆ G.verts) (hr : r ∈ G.verts) (hrS : r ∉ S)
    (h3 : (G.cut G.edges S).card = 3) : (G.cap S r).Cubic3 := by
  have hSne : (G.verts \ S).Nonempty := ⟨r, mem_sdiff.2 ⟨hr, hrS⟩⟩
  refine ⟨fun e he => ?_, fun v hv => ?_, fun T hT h1 h2 => ?_⟩
  · rw [mem_cap_edges] at he
    have := hG.loopless e he.1
    simp only [Multigraph.cap]
    split_ifs with a b b
    · exact this
    · exact fun h => hrS (h ▸ a)
    · exact fun h => hrS (h ▸ b)
    · tauto
  · rw [cap_cut_edges]
    rcases mem_insert.1 hv with rfl | hvS
    · rw [lift_singleton_cap hrS, cut_compl le_rfl, h3]
    · rw [lift_singleton_mem hrS hvS, hG.cubic v (hS hvS)]
  · rw [cap_cut_edges]
    exact hG.conn _ (lift_subset hS T) (lift_nonempty hSne hT h1) (lift_ne hS hSne hT h2)

/-- **Splicing in cut form.** If `F` is 2-edge-connected on both caps of a 3-edge cut, it is
2-edge-connected on `G`. -/
theorem cutTwo_splice {r' : V} (hrS : r ∉ S) (hr' : r' ∈ S)
    (h3 : (G.cut G.edges S).card = 3) {F : Finset E} (hF : F ⊆ G.edges)
    (h1 : (G.cap S r).CutTwo (F ∩ (G.cap S r).edges))
    (h2 : (G.cap (G.verts \ S) r').CutTwo (F ∩ (G.cap (G.verts \ S) r').edges)) :
    G.CutTwo F := by
  intro X hX hXne hXv
  have hrS' : r' ∉ G.verts \ S := by simp [hr']
  -- subsets of either side are cuts of the corresponding cap
  have k1 : ∀ P ⊆ S, P.Nonempty → 2 ≤ (G.cut F P).card := by
    intro P hP hne
    have hrP : r ∉ P := fun h => hrS (hP h)
    have := h1 P (hP.trans (subset_insert _ _)) hne fun h => hrP (by rw [h]; exact mem_insert_self _ _)
    rwa [cap_cut hF, lift, ite_eq_right hrP, inter_eq_left.2 hP] at this
  have k2 : ∀ P ⊆ G.verts \ S, P.Nonempty → 2 ≤ (G.cut F P).card := by
    intro P hP hne
    have hrP : r' ∉ P := fun h => hrS' (hP h)
    have := h2 P (hP.trans (subset_insert _ _)) hne fun h => hrP (by rw [h]; exact mem_insert_self _ _)
    rwa [cap_cut hF, lift, ite_eq_right hrP, inter_eq_left.2 hP] at this
  have hS3 : (G.cut F S).card ≤ 3 := h3 ▸ card_le_card (cut_mono hF S)
  set m₁ := ∑ e ∈ F, if (G.src e ∈ S ∧ G.tgt e ∈ S) ∧ G.Crosses X e then 1 else 0 with hm₁
  set m₂ := ∑ e ∈ F, if (G.src e ∉ S ∧ G.tgt e ∉ S) ∧ G.Crosses X e then 1 else 0 with hm₂
  have e1 : (G.cut F (S ∩ X)).card + (G.cut F (S \ X)).card = (G.cut F S).card + 2 * m₁ := by
    simp only [card_cut_eq_sum, hm₁, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [Crosses, mem_inter, mem_sdiff]
    by_cases a : G.src e ∈ S <;> by_cases b : G.tgt e ∈ S <;> by_cases c : G.src e ∈ X <;>
      by_cases d : G.tgt e ∈ X <;> simp [a, b, c, d]
  have e2 : (G.cut F ((G.verts \ S) ∩ X)).card + (G.cut F ((G.verts \ S) \ X)).card
      = (G.cut F S).card + 2 * m₂ := by
    simp only [card_cut_eq_sum, hm₂, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    have h1 := G.src_mem e (hF he)
    have h2 := G.tgt_mem e (hF he)
    simp only [Crosses, mem_inter, mem_sdiff, h1, h2, true_and]
    by_cases a : G.src e ∈ S <;> by_cases b : G.tgt e ∈ S <;> by_cases c : G.src e ∈ X <;>
      by_cases d : G.tgt e ∈ X <;> simp [a, b, c, d]
  have e3 : m₁ + m₂ ≤ (G.cut F X).card := by
    simp only [card_cut_eq_sum, hm₁, hm₂, ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    by_cases a : G.src e ∈ S <;> by_cases b : G.tgt e ∈ S <;> by_cases c : G.Crosses X e <;>
      simp [a, b, c]
  have hcompl : (G.cut F (G.verts \ X)).card = (G.cut F X).card := by rw [cut_compl hF]
  rcases (S ∩ X).eq_empty_or_nonempty with p1 | p1
  · -- `X` lies outside `S`
    refine k2 X (fun v hv => mem_sdiff.2 ⟨hX hv, fun h => ?_⟩) hXne
    have : v ∈ S ∩ X := mem_inter.2 ⟨h, hv⟩
    simp [p1] at this
  rcases ((G.verts \ S) ∩ X).eq_empty_or_nonempty with p2 | p2
  · refine k1 X (fun v hv => ?_) hXne
    by_contra h
    have : v ∈ (G.verts \ S) ∩ X := mem_inter.2 ⟨mem_sdiff.2 ⟨hX hv, h⟩, hv⟩
    simp [p2] at this
  have hcne : (G.verts \ X).Nonempty := by
    rw [sdiff_nonempty]; exact fun h => hXv (Subset.antisymm hX h)
  rcases (S \ X).eq_empty_or_nonempty with p3 | p3
  · rw [← hcompl]
    refine k2 _ (fun v hv => ?_) hcne
    rw [mem_sdiff] at hv ⊢
    refine ⟨hv.1, fun h => ?_⟩
    have : v ∈ S \ X := mem_sdiff.2 ⟨h, hv.2⟩
    simp [p3] at this
  rcases ((G.verts \ S) \ X).eq_empty_or_nonempty with p4 | p4
  · rw [← hcompl]
    refine k1 _ (fun v hv => ?_) hcne
    rw [mem_sdiff] at hv
    by_contra h
    have : v ∈ (G.verts \ S) \ X := mem_sdiff.2 ⟨mem_sdiff.2 ⟨hv.1, h⟩, hv.2⟩
    simp [p4] at this
  have a1 := k1 _ inter_subset_left p1
  have a2 := k2 _ inter_subset_left p2
  have a3 := k1 _ sdiff_subset p3
  have a4 := k2 _ sdiff_subset p4
  omega

end Multigraph

open Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E}

/-- In a cap, at most one of the three port edges is omitted. -/
theorem trace_card_le {S : Finset V} {r : V} (hrS : r ∉ S) (hSn : S.Nonempty)
    (h3 : (G.cut G.edges S).card = 3) {D : Finset E}
    (h : (G.cap S r).CutTwo ((G.cap S r).edges \ D)) : (D ∩ G.cut G.edges S).card ≤ 1 := by
  have h1 := h {r} (by simp [Multigraph.cap]) (singleton_nonempty r) (by
    intro h
    obtain ⟨v, hv⟩ := hSn
    have : v ∈ ({r} : Finset V) := by rw [h]; exact mem_insert_of_mem hv
    exact hrS (mem_singleton.1 this ▸ hv))
  have h2 : (G.cap S r).cut ((G.cap S r).edges \ D) {r} = G.cut G.edges S \ D := by
    have : (G.cap S r).cut (G.cap S r).edges {r} = G.cut G.edges S := by
      rw [cap_cut_edges, lift_singleton_cap hrS, cut_compl le_rfl]
    rw [← this]; ext e; simp only [mem_cut, mem_sdiff]; tauto
  rw [h2] at h1
  have := card_sdiff_add_card_inter (G.cut G.edges S) D
  rw [inter_comm] at this
  omega

/-- **Splicing laws across a 3-edge cut.** -/
theorem splice {S : Finset V} {r r' : V} (hr : r ∈ G.verts) (hrS : r ∉ S)
    (hr' : r' ∈ S) (h3 : (G.cut G.edges S).card = 3) {M : Finset E} (hM : M ⊆ G.edges) {q : ℚ}
    (h1 : HasLaw (G.cap S r) (M ∩ (G.cap S r).edges) fun _ => q)
    (h2 : HasLaw (G.cap (G.verts \ S) r') (M ∩ (G.cap (G.verts \ S) r').edges) fun _ => q) :
    HasLaw G M fun _ => q := by
  obtain ⟨Ω₁, i₁, p₁, D₁, a1, a2, a3, a4⟩ := h1
  obtain ⟨Ω₂, i₂, p₂, D₂, b1, b2, b3, b4⟩ := h2
  have hrS' : r' ∉ G.verts \ S := by simp [hr']
  set C := G.cut G.edges S with hC
  have hC' : G.cut G.edges (G.verts \ S) = C := cut_compl le_rfl S
  have hCe1 : C ⊆ (G.cap S r).edges := fun e he => by
    rw [hC, mem_cut, Crosses] at he; rw [mem_cap_edges]; exact ⟨he.1, by tauto⟩
  have hCe2 : C ⊆ (G.cap (G.verts \ S) r').edges := fun e he => by
    rw [hC, mem_cut, Crosses] at he; rw [mem_cap_edges, mem_sdiff, mem_sdiff]
    exact ⟨he.1, by have := G.src_mem e he.1; have := G.tgt_mem e he.1; tauto⟩
  have hinter : ∀ e, e ∈ (G.cap S r).edges → e ∈ (G.cap (G.verts \ S) r').edges → e ∈ C := by
    intro e h1 h2
    rw [mem_cap_edges] at h1 h2
    simp only [mem_sdiff] at h2
    rw [hC, mem_cut, Crosses]
    exact ⟨h1.1, by tauto⟩
  have hunion : ∀ e ∈ G.edges, e ∈ (G.cap S r).edges ∨ e ∈ (G.cap (G.verts \ S) r').edges := by
    intro e he
    simp only [mem_cap_edges, mem_sdiff]
    have := G.src_mem e he
    tauto
  have hM1 : C ∩ (M ∩ (G.cap S r).edges) = C ∩ M := by
    ext e; simp only [mem_inter]; have := @hCe1 e; tauto
  have hM2 : C ∩ (M ∩ (G.cap (G.verts \ S) r').edges) = C ∩ M := by
    ext e; simp only [mem_inter]; have := @hCe2 e; tauto
  have t1 : ∀ ω, p₁ ω ≠ 0 → (D₁ ω ∩ C).card ≤ 1 := fun ω hω =>
    trace_card_le hrS ⟨r', hr'⟩ h3 (a3 ω hω).2
  have t2 : ∀ ω, p₂ ω ≠ 0 → (D₂ ω ∩ C).card ≤ 1 := fun ω hω => by
    have := trace_card_le (S := G.verts \ S) hrS' ⟨r, mem_sdiff.2 ⟨hr, hrS⟩⟩ (by rw [hC', h3])
      (b3 ω hω).2
    rwa [hC'] at this
  obtain ⟨p, c1, c2, c3, c4⟩ := exists_coupling p₁ p₂ (fun ω => D₁ ω ∩ C) (fun ω => D₂ ω ∩ C) a1 b1
    fun t => by
      rw [trace_law p₁ D₁ C _ q a2 (fun ω h => (a3 ω h).1) t1 a4 t,
        trace_law p₂ D₂ C _ q b2 (fun ω h => (b3 ω h).1) t2 b4 t, hM1, hM2]
  -- on the support, each side sees exactly its own omissions
  have s1 : ∀ a b, p a b ≠ 0 → ∀ e ∈ (G.cap S r).edges, e ∈ D₁ a ∪ D₂ b ↔ e ∈ D₁ a := by
    intro a b hab e he
    obtain ⟨-, u2, u3⟩ := c2 a b hab
    rw [mem_union]
    refine ⟨fun h => h.elim id fun h => ?_, Or.inl⟩
    have := hinter e he (mem_inter.1 ((b3 b u2).1 h)).2
    exact (mem_inter.1 (u3 ▸ mem_inter.2 ⟨h, this⟩ : e ∈ D₁ a ∩ C)).1
  have s2 : ∀ a b, p a b ≠ 0 → ∀ e ∈ (G.cap (G.verts \ S) r').edges,
      e ∈ D₁ a ∪ D₂ b ↔ e ∈ D₂ b := by
    intro a b hab e he
    obtain ⟨u1, -, u3⟩ := c2 a b hab
    rw [mem_union]
    refine ⟨fun h => h.elim (fun h => ?_) id, Or.inr⟩
    have := hinter e (mem_inter.1 ((a3 a u1).1 h)).2 he
    exact (mem_inter.1 (u3 ▸ mem_inter.2 ⟨h, this⟩ : e ∈ D₂ b ∩ C)).1
  refine ⟨Ω₁ × Ω₂, inferInstance, fun ω => p ω.1 ω.2, fun ω => D₁ ω.1 ∪ D₂ ω.2,
    fun ω => c1 _ _, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]; simp only [c3, a2]
  · rintro ⟨a, b⟩ hab
    dsimp only at hab ⊢
    obtain ⟨u1, u2, -⟩ := c2 a b hab
    refine ⟨union_subset ((a3 a u1).1.trans inter_subset_left)
      ((b3 b u2).1.trans inter_subset_left), ?_⟩
    refine cutTwo_splice hrS hr' h3 sdiff_subset ?_ ?_
    · convert (a3 a u1).2 using 1
      ext e; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, fun h => h2 ((s1 a b hab e h3).2 h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨cap_edges_subset h1, fun h => h2 ((s1 a b hab e h1).1 h)⟩, h1⟩
    · convert (b3 b u2).2 using 1
      ext e; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, fun h => h2 ((s2 a b hab e h3).2 h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨cap_edges_subset h1, fun h => h2 ((s2 a b hab e h1).1 h)⟩, h1⟩
  · intro e he
    rcases hunion e (hM he) with h | h
    · rw [← a4 e (mem_inter.2 ⟨he, h⟩), Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      have : ∀ b, (if e ∈ D₁ a ∪ D₂ b then p a b else 0) = if e ∈ D₁ a then p a b else 0 := by
        intro b
        by_cases hab : p a b = 0
        · simp [hab]
        · simp only [s1 a b hab e h]
      simp only [this]
      split_ifs
      · exact c3 a
      · simp
    · rw [← b4 e (mem_inter.2 ⟨he, h⟩), Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun b _ => ?_
      have : ∀ a, (if e ∈ D₁ a ∪ D₂ b then p a b else 0) = if e ∈ D₂ b then p a b else 0 := by
        intro a
        by_cases hab : p a b = 0
        · simp [hab]
        · simp only [s2 a b hab e h]
      simp only [this]
      split_ifs
      · exact c4 b
      · simp

end CrownJewels
