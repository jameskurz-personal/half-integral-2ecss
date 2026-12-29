module

public import CrownJewels.Cap

/-!
# Deleting an edge of a cubic atom and suppressing its ends

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

`Config` records an edge `e = xy` of a cubic graph with the other two edges `k, g` at `x` and
`k', g'` at `y`. `suppress` deletes `e` and replaces the path `k, g` by one edge and the path
`k', g'` by one edge. The two new edges reuse the labels `g` and `g'`. With this convention an
omitted set of the smaller graph is literally an omitted set of the larger one: if the shortcut `g`
is omitted, then the arm `g` is omitted and the arm `k` is kept.
-/

@[expose] public section

namespace CrownJewels

open Finset

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- An essential shore has at least two vertices on each side. -/
def Essential (G : Multigraph V E) (S : Finset V) : Prop :=
  S ⊆ G.verts ∧ 2 ≤ S.card ∧ 2 ≤ (G.verts \ S).card

/-- A cubic atom: loopless, cubic, 3-edge-connected, with no essential 3-edge cut. -/
structure CubicAtom (G : Multigraph V E) : Prop extends G.Cubic3 where
  atom : ∀ S, G.Essential S → (G.cut G.edges S).card ≠ 3

theorem Essential.proper {G : Multigraph V E} {S : Finset V} (h : G.Essential S) :
    S.Nonempty ∧ S ≠ G.verts := by
  refine ⟨card_pos.1 (by have := h.2.1; omega), fun hS => ?_⟩
  have := h.2.2
  rw [hS] at this; simp at this

theorem CubicAtom.four_le {G : Multigraph V E} (hG : G.CubicAtom) {S : Finset V}
    (h : G.Essential S) : 4 ≤ (G.cut G.edges S).card := by
  have h1 := hG.conn S h.1 h.proper.1 h.proper.2
  have h2 := hG.atom S h
  omega

/-- The edge `e = xy` with the other two edges at each end. -/
structure Config (G : Multigraph V E) (x y a b c d : V) (e k g k' g' : E) : Prop where
  xy : x ≠ y
  he : G.Joins e x y
  hk : G.Joins k x a
  hg : G.Joins g x b
  hk' : G.Joins k' y c
  hg' : G.Joins g' y d
  hx : G.cut G.edges {x} = {e, k, g}
  hy : G.cut G.edges {y} = {e, k', g'}
  ek : e ≠ k
  eg : e ≠ g
  kg : k ≠ g
  ek' : e ≠ k'
  eg' : e ≠ g'
  kg' : k' ≠ g'
  kk : k ≠ k'
  kg1 : k ≠ g'
  gk : g ≠ k'
  gg : g ≠ g'
  ax : a ≠ x
  ay : a ≠ y
  bx : b ≠ x
  «by» : b ≠ y
  cx : c ≠ x
  cy : c ≠ y
  dx : d ≠ x
  dy : d ≠ y
  ab : a ≠ b
  cd : c ≠ d

theorem Joins.mem {G : Multigraph V E} {e : E} {u v : V} (h : G.Joins e u v) (he : e ∈ G.edges) :
    u ∈ G.verts ∧ v ∈ G.verts := by
  have h1 := G.src_mem e he
  have h2 := G.tgt_mem e he
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩

namespace Config

variable {G : Multigraph V E} {x y a b c d : V} {e k g k' g' : E}

theorem mem (h : G.Config x y a b c d e k g k' g') :
    e ∈ G.edges ∧ k ∈ G.edges ∧ g ∈ G.edges ∧ k' ∈ G.edges ∧ g' ∈ G.edges := by
  have h1 : ∀ f ∈ ({e, k, g} : Finset E), f ∈ G.edges := fun f hf => (mem_cut.1 (h.hx ▸ hf)).1
  have h2 : ∀ f ∈ ({e, k', g'} : Finset E), f ∈ G.edges := fun f hf => (mem_cut.1 (h.hy ▸ hf)).1
  exact ⟨h1 _ (by simp), h1 _ (by simp), h1 _ (by simp), h2 _ (by simp), h2 _ (by simp)⟩

theorem mem_verts (h : G.Config x y a b c d e k g k' g') :
    x ∈ G.verts ∧ y ∈ G.verts ∧ a ∈ G.verts ∧ b ∈ G.verts ∧ c ∈ G.verts ∧ d ∈ G.verts := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.mem
  exact ⟨(h.he.mem h1).1, (h.he.mem h1).2, (h.hk.mem h2).2, (h.hg.mem h3).2, (h.hk'.mem h4).2,
    (h.hg'.mem h5).2⟩

/-- Edges outside the configuration do not touch `x` or `y`. -/
theorem ends_ne (h : G.Config x y a b c d e k g k' g') (hl : G.Loopless) {f : E}
    (hf : f ∈ G.edges) (h1 : f ≠ e) (h2 : f ≠ k) (h3 : f ≠ g) (h4 : f ≠ k') (h5 : f ≠ g') :
    G.src f ≠ x ∧ G.src f ≠ y ∧ G.tgt f ≠ x ∧ G.tgt f ≠ y := by
  have hx : f ∉ G.cut G.edges {x} := by rw [h.hx]; simp [h1, h2, h3]
  have hy : f ∉ G.cut G.edges {y} := by rw [h.hy]; simp [h1, h4, h5]
  have := hl f hf
  simp only [mem_cut, hf, true_and, Crosses, not_not, mem_singleton] at hx hy
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact this (h.trans (hx.1 h).symm)
  · exact this (h.trans (hy.1 h).symm)
  · exact this ((hx.2 h).trans h.symm)
  · exact this ((hy.2 h).trans h.symm)

/-- Delete `e` and suppress its ends. The shortcuts keep the labels `g` and `g'`. -/
def suppress (h : G.Config x y a b c d e k g k' g') (hl : G.Loopless) : Multigraph V E where
  verts := G.verts \ {x, y}
  edges := G.edges \ {e, k, k'}
  src f := if f = g then a else if f = g' then c else G.src f
  tgt f := if f = g then b else if f = g' then d else G.tgt f
  src_mem f hf := by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := h.mem_verts
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hf ⊢
    split_ifs with i1 i2
    · exact ⟨h3, h.ax, h.ay⟩
    · exact ⟨h5, h.cx, h.cy⟩
    · have := h.ends_ne hl hf.1 hf.2.1 hf.2.2.1 i1 hf.2.2.2 i2
      exact ⟨G.src_mem f hf.1, this.1, this.2.1⟩
  tgt_mem f hf := by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := h.mem_verts
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hf ⊢
    split_ifs with i1 i2
    · exact ⟨h4, h.bx, h.by⟩
    · exact ⟨h6, h.dx, h.dy⟩
    · have := h.ends_ne hl hf.1 hf.2.1 hf.2.2.1 i1 hf.2.2.2 i2
      exact ⟨G.tgt_mem f hf.1, this.2.2.1, this.2.2.2⟩

variable (h : G.Config x y a b c d e k g k' g') (hl : G.Loopless)

/-- The edges away from the configuration. -/
def rest (_h : G.Config x y a b c d e k g k' g') : Finset E := G.edges \ {e, k, g, k', g'}

theorem sum_edges (φ : E → ℕ) :
    ∑ f ∈ G.edges, φ f = ∑ f ∈ h.rest, φ f + (φ e + φ k + φ g + φ k' + φ g') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.mem
  have hsub : ({e, k, g, k', g'} : Finset E) ⊆ G.edges := by
    intro f hf; simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> assumption
  rw [rest, ← sum_sdiff hsub]
  congr 1
  rw [sum_insert (by simp [h.ek, h.eg, h.ek', h.eg']), sum_insert (by simp [h.kg, h.kk, h.kg1]),
    sum_insert (by simp [h.gk, h.gg]), sum_insert (by simp [h.kg']), sum_singleton]
  ring

theorem sum_suppress (φ : E → ℕ) :
    ∑ f ∈ (h.suppress hl).edges, φ f = ∑ f ∈ h.rest, φ f + (φ g + φ g') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.mem
  have hsub : ({g, g'} : Finset E) ⊆ (h.suppress hl).edges := by
    intro f hf; simp only [mem_insert, mem_singleton] at hf
    simp only [suppress, mem_sdiff, mem_insert, mem_singleton, not_or]
    rcases hf with rfl | rfl
    · exact ⟨h3, h.eg.symm, h.kg.symm, h.gk⟩
    · exact ⟨h5, h.eg'.symm, h.kg1.symm, h.kg'.symm⟩
  have hr : h.rest = (h.suppress hl).edges \ {g, g'} := by
    ext f; simp only [rest, suppress, mem_sdiff, mem_insert, mem_singleton]; tauto
  rw [hr, ← sum_sdiff hsub]
  congr 1
  rw [sum_insert (by simp [h.gg]), sum_singleton]

/-- The indicator that `f` is kept and crosses `S`. -/
def ind (G : Multigraph V E) (D : Finset E) (S : Finset V) (f : E) : ℕ :=
  if f ∉ D ∧ G.Crosses S f then 1 else 0

theorem card_cut_sdiff (G : Multigraph V E) (D : Finset E) (S : Finset V) :
    (G.cut (G.edges \ D) S).card = ∑ f ∈ G.edges, ind G D S f := by
  have : G.cut (G.edges \ D) S = G.edges.filter fun f => f ∉ D ∧ G.Crosses S f := by
    ext f; simp only [mem_cut, mem_sdiff, mem_filter]; tauto
  rw [this, card_filter]; rfl

/-- The cut of `G` at `S`, split into edges away from the configuration and the five special
edges. -/
theorem cut_G (D : Finset E) (S : Finset V) :
    (G.cut (G.edges \ D) S).card = ∑ f ∈ h.rest, ind G D S f +
      ((if e ∉ D ∧ ¬ (x ∈ S ↔ y ∈ S) then 1 else 0) + (if k ∉ D ∧ ¬ (x ∈ S ↔ a ∈ S) then 1 else 0) +
        (if g ∉ D ∧ ¬ (x ∈ S ↔ b ∈ S) then 1 else 0) +
        (if k' ∉ D ∧ ¬ (y ∈ S ↔ c ∈ S) then 1 else 0) +
        (if g' ∉ D ∧ ¬ (y ∈ S ↔ d ∈ S) then 1 else 0)) := by
  rw [card_cut_sdiff, h.sum_edges]
  simp only [ind, h.he.crosses, h.hk.crosses, h.hg.crosses, h.hk'.crosses, h.hg'.crosses]

/-- The cut of the suppressed graph at `S'`, in terms of any `S` that agrees with `S'` off
`{x, y}`. -/
theorem cut_H (D D' : Finset E) (S S' : Finset V) (hD : ∀ f ∈ h.rest, f ∈ D' ↔ f ∈ D)
    (hS : ∀ v, v ≠ x → v ≠ y → (v ∈ S' ↔ v ∈ S)) :
    ((h.suppress hl).cut ((h.suppress hl).edges \ D') S').card = ∑ f ∈ h.rest, ind G D S f +
      ((if g ∉ D' ∧ ¬ (a ∈ S ↔ b ∈ S) then 1 else 0) +
        (if g' ∉ D' ∧ ¬ (c ∈ S ↔ d ∈ S) then 1 else 0)) := by
  rw [card_cut_sdiff, h.sum_suppress hl]
  congr 1
  · refine sum_congr rfl fun f hf => ?_
    have hf' := hf
    simp only [rest, mem_sdiff, mem_insert, mem_singleton, not_or] at hf
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
    have := h.ends_ne hl h1 h2 h3 h4 h5 h6
    simp only [ind, hD f hf', Crosses, suppress, h4, h6, ite_false, hS _ this.1 this.2.1,
      hS _ this.2.2.1 this.2.2.2]
    rfl
  · simp only [ind, Crosses, suppress, h.gg.symm, ite_true, ite_false, hS _ h.ax h.ay,
      hS _ h.bx h.by, hS _ h.cx h.cy, hS _ h.dx h.dy]

theorem cut_G_full (S : Finset V) :
    (G.cut G.edges S).card = ∑ f ∈ h.rest, ind G ∅ S f +
      ((if ¬ (x ∈ S ↔ y ∈ S) then 1 else 0) + (if ¬ (x ∈ S ↔ a ∈ S) then 1 else 0) +
        (if ¬ (x ∈ S ↔ b ∈ S) then 1 else 0) + (if ¬ (y ∈ S ↔ c ∈ S) then 1 else 0) +
        (if ¬ (y ∈ S ↔ d ∈ S) then 1 else 0)) := by
  have := h.cut_G ∅ S
  simpa using this

theorem cut_H_full (S S' : Finset V) (hS : ∀ v, v ≠ x → v ≠ y → (v ∈ S' ↔ v ∈ S)) :
    ((h.suppress hl).cut (h.suppress hl).edges S').card = ∑ f ∈ h.rest, ind G ∅ S f +
      ((if ¬ (a ∈ S ↔ b ∈ S) then 1 else 0) + (if ¬ (c ∈ S ↔ d ∈ S) then 1 else 0)) := by
  have := h.cut_H hl ∅ ∅ S S' (by simp) hS
  simpa using this

theorem mem_sup_verts {v : V} : v ∈ (h.suppress hl).verts ↔ v ∈ G.verts ∧ v ≠ x ∧ v ≠ y := by
  simp [suppress]

theorem abcd_mem : a ∈ (h.suppress hl).verts ∧ b ∈ (h.suppress hl).verts ∧
    c ∈ (h.suppress hl).verts ∧ d ∈ (h.suppress hl).verts := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := h.mem_verts
  simp only [mem_sup_verts]
  exact ⟨⟨h3, h.ax, h.ay⟩, ⟨h4, h.bx, h.by⟩, ⟨h5, h.cx, h.cy⟩, ⟨h6, h.dx, h.dy⟩⟩

theorem card_verts : (h.suppress hl).verts.card + 2 = G.verts.card := by
  have hsub : ({x, y} : Finset V) ⊆ G.verts := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    exacts [h.mem_verts.1, h.mem_verts.2.1]
  have := card_sdiff_add_card_eq_card hsub
  rwa [card_pair h.xy] at this

/-- **Lifting.** If `D'` leaves the suppressed graph 2-edge-connected, then `D'`, together with `e`
when both shortcuts are kept, leaves `G` 2-edge-connected. -/
theorem lift_cutTwo {D' : Finset E} (hD' : D' ⊆ (h.suppress hl).edges)
    (hcut : (h.suppress hl).CutTwo ((h.suppress hl).edges \ D')) :
    G.CutTwo (G.edges \ if g ∉ D' ∧ g' ∉ D' then insert e D' else D') := by
  intro S hS hne hnv
  set D := if g ∉ D' ∧ g' ∉ D' then insert e D' else D' with hDdef
  have he : e ∈ D ↔ g ∉ D' ∧ g' ∉ D' := by
    have : e ∉ D' := fun h' => by have := hD' h'; simp [suppress] at this
    rw [hDdef]; split_ifs with hh <;> simp [hh, this]
  have hne' : ∀ f, f ≠ e → (f ∈ D ↔ f ∈ D') := by
    intro f hf; rw [hDdef]; split_ifs <;> simp [hf]
  have hk : k ∉ D := by
    rw [hne' k h.ek.symm]; intro h'; have := hD' h'; simp [suppress] at this
  have hk' : k' ∉ D := by
    rw [hne' k' h.ek'.symm]; intro h'; have := hD' h'; simp [suppress] at this
  have hrest : ∀ f ∈ h.rest, f ∈ D' ↔ f ∈ D := fun f hf => by
    simp only [rest, mem_sdiff, mem_insert, mem_singleton, not_or] at hf
    exact (hne' f hf.2.1).symm
  rw [h.cut_G D S]
  simp only [he, hk, hk', hne' g h.eg.symm, hne' g' h.eg'.symm, not_false_eq_true, true_and]
  obtain ⟨m1, m2, m3, m4⟩ := h.abcd_mem hl
  set S' := S \ {x, y} with hS'
  have hS'mem : ∀ v, v ≠ x → v ≠ y → (v ∈ S' ↔ v ∈ S) := fun v h1 h2 => by simp [hS', h1, h2]
  by_cases p1 : S' = ∅
  · have ha : a ∉ S := by rw [← hS'mem a h.ax h.ay, p1]; simp
    have hb : b ∉ S := by rw [← hS'mem b h.bx h.by, p1]; simp
    have hc : c ∉ S := by rw [← hS'mem c h.cx h.cy, p1]; simp
    have hd : d ∉ S := by rw [← hS'mem d h.dx h.dy, p1]; simp
    have hxy : x ∈ S ∨ y ∈ S := by
      obtain ⟨v, hv⟩ := hne
      by_contra hcon
      push Not at hcon
      have : v ∈ S' := by
        rw [hS'mem v (fun h => hcon.1 (h ▸ hv)) (fun h => hcon.2 (h ▸ hv))]; exact hv
      simp [p1] at this
    simp only [ha, hb, hc, hd]
    by_cases q1 : x ∈ S <;> by_cases q2 : y ∈ S <;> by_cases q3 : g ∈ D' <;>
      by_cases q4 : g' ∈ D' <;> simp [q1, q2, q3, q4] at hxy ⊢
  by_cases p2 : S' = (h.suppress hl).verts
  · have ha : a ∈ S := by rw [← hS'mem a h.ax h.ay, p2]; exact m1
    have hb : b ∈ S := by rw [← hS'mem b h.bx h.by, p2]; exact m2
    have hc : c ∈ S := by rw [← hS'mem c h.cx h.cy, p2]; exact m3
    have hd : d ∈ S := by rw [← hS'mem d h.dx h.dy, p2]; exact m4
    have hxy : x ∉ S ∨ y ∉ S := by
      by_contra hcon
      push Not at hcon
      refine hnv (Subset.antisymm hS fun v hv => ?_)
      by_cases hvx : v = x
      · exact hvx ▸ hcon.1
      by_cases hvy : v = y
      · exact hvy ▸ hcon.2
      rw [← hS'mem v hvx hvy, p2, h.mem_sup_verts]; exact ⟨hv, hvx, hvy⟩
    simp only [ha, hb, hc, hd]
    by_cases q1 : x ∈ S <;> by_cases q2 : y ∈ S <;> by_cases q3 : g ∈ D' <;>
      by_cases q4 : g' ∈ D' <;> simp [q1, q2, q3, q4] at hxy ⊢
  · have h2 := hcut S' (fun v hv => by
      rw [hS', mem_sdiff] at hv
      rw [h.mem_sup_verts]; simp only [mem_insert, mem_singleton, not_or] at hv
      exact ⟨hS hv.1, hv.2⟩) (ne_empty_iff_nonempty.1 p1) p2
    rw [h.cut_H hl D D' S S' hrest hS'mem] at h2
    refine h2.trans (Nat.add_le_add_left ?_ _)
    by_cases q1 : x ∈ S <;> by_cases q2 : y ∈ S <;> by_cases q3 : g ∈ D' <;>
      by_cases q4 : g' ∈ D' <;> by_cases q5 : a ∈ S <;> by_cases q6 : b ∈ S <;>
      by_cases q7 : c ∈ S <;> by_cases q8 : d ∈ S <;> simp [q1, q2, q3, q4, q5, q6, q7, q8]

theorem single_cut {v : V} (hv : v ∈ (h.suppress hl).verts) :
    ((h.suppress hl).cut (h.suppress hl).edges {v}).card = (G.cut G.edges {v}).card := by
  rw [h.mem_sup_verts] at hv
  rw [h.cut_G_full {v}, h.cut_H_full hl {v} {v} fun _ _ _ => Iff.rfl]
  simp only [mem_singleton, hv.2.1.symm, hv.2.2.symm]
  have h1 := h.ab
  have h2 := h.cd
  by_cases q1 : a = v <;> by_cases q2 : b = v <;> by_cases q3 : c = v <;> by_cases q4 : d = v <;>
    simp [q1, q2, q3, q4] <;> first | exact h1 (q1.trans q2.symm) | exact h2 (q3.trans q4.symm)

/-- The suppressed graph of a cubic atom is cubic and 3-edge-connected. -/
theorem suppress_cubic3 (hG : G.CubicAtom) : (h.suppress hl).Cubic3 := by
  have hcub : ∀ v ∈ (h.suppress hl).verts,
      ((h.suppress hl).cut (h.suppress hl).edges {v}).card = 3 := fun v hv => by
    rw [h.single_cut hl hv, hG.cubic v ((h.mem_sup_verts hl).1 hv).1]
  refine ⟨fun f hf => ?_, hcub, fun S' hS' hne hnv => ?_⟩
  · simp only [suppress, mem_sdiff, mem_insert, mem_singleton, not_or] at hf ⊢
    split_ifs
    exacts [h.ab, h.cd, hl f hf.1]
  · by_contra hlt
    push Not at hlt
    -- place `x` and `y` so that the lifted cut grows by at most one
    obtain ⟨S, hS, hSS', hSG⟩ : ∃ S ⊆ G.verts, (∀ v, v ≠ x → v ≠ y → (v ∈ S' ↔ v ∈ S)) ∧
        (G.cut G.edges S).card ≤ ((h.suppress hl).cut (h.suppress hl).edges S').card + 1 := by
      let S := S' ∪ ((if a ∈ S' ∧ b ∈ S' then {x} else ∅) ∪ (if c ∈ S' ∧ d ∈ S' then {y} else ∅))
      have hx' : x ∉ S' := fun h' => ((h.mem_sup_verts hl).1 (hS' h')).2.1 rfl
      have hy' : y ∉ S' := fun h' => ((h.mem_sup_verts hl).1 (hS' h')).2.2 rfl
      have hSS' : ∀ v, v ≠ x → v ≠ y → (v ∈ S' ↔ v ∈ S) := fun v h1 h2 => by
        simp only [S, mem_union]; split_ifs <;> simp [h1, h2]
      have hxS : x ∈ S ↔ a ∈ S' ∧ b ∈ S' := by
        simp only [S, mem_union, hx', false_or]; split_ifs <;> simp [*, h.xy]
      have hyS : y ∈ S ↔ c ∈ S' ∧ d ∈ S' := by
        simp only [S, mem_union, hy', false_or]; split_ifs <;> simp [*, h.xy.symm]
      refine ⟨S, ?_, hSS', ?_⟩
      · intro v hv
        by_cases h1 : v = x
        · exact h1 ▸ h.mem_verts.1
        by_cases h2 : v = y
        · exact h2 ▸ h.mem_verts.2.1
        exact ((h.mem_sup_verts hl).1 (hS' ((hSS' v h1 h2).2 hv))).1
      · rw [h.cut_G_full S, h.cut_H_full hl S S' hSS', add_assoc (∑ f ∈ h.rest, _) _ 1]
        refine Nat.add_le_add_left ?_ _
        simp only [hxS, hyS, ← hSS' a h.ax h.ay, ← hSS' b h.bx h.by, ← hSS' c h.cx h.cy,
          ← hSS' d h.dx h.dy]
        by_cases q5 : a ∈ S' <;> by_cases q6 : b ∈ S' <;>
          by_cases q7 : c ∈ S' <;> by_cases q8 : d ∈ S' <;> simp [q5, q6, q7, q8]
    have hsub : S' ⊆ S := fun v hv =>
      (hSS' v ((h.mem_sup_verts hl).1 (hS' hv)).2.1 ((h.mem_sup_verts hl).1 (hS' hv)).2.2).1 hv
    have hsub' : (h.suppress hl).verts \ S' ⊆ G.verts \ S := fun v hv => by
      rw [mem_sdiff, h.mem_sup_verts] at hv
      rw [mem_sdiff, ← hSS' v hv.1.2.1 hv.1.2.2]; exact ⟨hv.1.1, hv.2⟩
    have hcne : ((h.suppress hl).verts \ S').Nonempty := by
      rw [sdiff_nonempty]; exact fun h' => hnv (Subset.antisymm hS' h')
    have c1 := card_le_card hsub
    have c2 := card_le_card hsub'
    have c3 := hne.card_pos
    have c4 := hcne.card_pos
    -- a shore of size one contradicts cubicity
    have c5 : S'.card ≠ 1 := fun h' => by
      obtain ⟨v, hv⟩ := card_eq_one.1 h'
      have := hcub v (hS' (by rw [hv]; simp))
      rw [← hv] at this; omega
    have c6 : ((h.suppress hl).verts \ S').card ≠ 1 := fun h' => by
      obtain ⟨v, hv⟩ := card_eq_one.1 h'
      have h1 : v ∈ (h.suppress hl).verts \ S' := by rw [hv]; simp
      have := hcub v (mem_sdiff.1 h1).1
      rw [← hv, cut_compl le_rfl] at this; omega
    have := hG.four_le (S := S) ⟨hS, by omega, by omega⟩
    omega

/-- Every essential 3-edge cut of the suppressed graph separates the two shortcuts. -/
theorem separates (hG : G.CubicAtom) {S' : Finset V} (hS' : (h.suppress hl).Essential S')
    (h3 : ((h.suppress hl).cut (h.suppress hl).edges S').card = 3) :
    (a ∈ S' ∧ b ∈ S' ∧ c ∉ S' ∧ d ∉ S') ∨ (a ∉ S' ∧ b ∉ S' ∧ c ∈ S' ∧ d ∈ S') := by
  have hx' : x ∉ S' := fun h' => ((h.mem_sup_verts hl).1 (hS'.1 h')).2.1 rfl
  have hy' : y ∉ S' := fun h' => ((h.mem_sup_verts hl).1 (hS'.1 h')).2.2 rfl
  have hsv : S' ⊆ G.verts := fun v hv => ((h.mem_sup_verts hl).1 (hS'.1 hv)).1
  have e1 : G.Essential S' := by
    refine ⟨hsv, hS'.2.1, hS'.2.2.trans (card_le_card fun v hv => ?_)⟩
    rw [mem_sdiff, h.mem_sup_verts] at hv; exact mem_sdiff.2 ⟨hv.1.1, hv.2⟩
  have e2 : G.Essential (S' ∪ {x, y}) := by
    refine ⟨union_subset hsv ?_, hS'.2.1.trans (card_le_card subset_union_left),
      hS'.2.2.trans (card_le_card fun v hv => ?_)⟩
    · intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [h.mem_verts.1, h.mem_verts.2.1]
    · rw [mem_sdiff, h.mem_sup_verts] at hv
      simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]; tauto
  have f1 := hG.four_le e1
  have f2 := hG.four_le e2
  rw [h.cut_G_full] at f1 f2
  have g1 := h.cut_H_full hl S' S' fun _ _ _ => Iff.rfl
  have g2 := h.cut_H_full hl (S' ∪ {x, y}) S' fun v h1 h2 => by simp [h1, h2]
  rw [h3] at g1 g2
  simp only [hx', hy'] at f1
  simp only [mem_union, mem_insert, mem_singleton, true_or, or_true, h.ax, h.ay, h.bx, h.by, h.cx,
    h.cy, h.dx, h.dy, or_false] at f2 g2
  by_cases q5 : a ∈ S' <;> by_cases q6 : b ∈ S' <;>
    by_cases q7 : c ∈ S' <;> by_cases q8 : d ∈ S' <;> simp [q5, q6, q7, q8] at f1 f2 g1 g2 ⊢ <;>
    omega

/-- A 3-edge cut of the suppressed graph that separates the shortcuts lifts to a 4-edge cut of
`G`, by putting `x` with the first shortcut and `y` with the second. -/
theorem lift_four_cut {S' : Finset V} (hS' : S' ⊆ (h.suppress hl).verts)
    (h3 : ((h.suppress hl).cut (h.suppress hl).edges S').card = 3)
    (ha : a ∉ S') (hb : b ∉ S') (hc : c ∈ S') (hd : d ∈ S') :
    (G.cut G.edges (insert y S')).card = 4 ∧
      G.cut G.edges (insert y S') ⊆ insert e ((h.suppress hl).cut (h.suppress hl).edges S') := by
  have hx' : x ∉ S' := fun h' => ((h.mem_sup_verts hl).1 (hS' h')).2.1 rfl
  constructor
  · rw [h.cut_G_full]
    rw [h.cut_H_full hl (insert y S') S' fun v h1 h2 => by simp [h2]] at h3
    simp only [mem_insert, h.ay, h.by, h.cy, h.dy, false_or, ha, hb, hc, hd, h.xy, hx', true_or]
      at h3 ⊢
    simp at h3 ⊢
    omega
  · intro f hf
    rw [mem_cut] at hf
    by_cases i1 : f = e
    · simp [i1]
    have n1 : ∀ {f u v}, G.Joins f u v → G.Crosses (insert y S') f →
        ¬ (u ∈ insert y S' ↔ v ∈ insert y S') := fun hj hc => (hj.crosses _).1 hc
    have i2 : f ≠ k := by
      rintro rfl; exact n1 h.hk hf.2 (by simp [h.xy, hx', h.ay, ha])
    have i3 : f ≠ g := by
      rintro rfl; exact n1 h.hg hf.2 (by simp [h.xy, hx', h.by, hb])
    have i4 : f ≠ k' := by
      rintro rfl; exact n1 h.hk' hf.2 (by simp [hc])
    have i5 : f ≠ g' := by
      rintro rfl; exact n1 h.hg' hf.2 (by simp [hd])
    have hn := h.ends_ne hl hf.1 i1 i2 i3 i4 i5
    refine mem_insert_of_mem (mem_cut.2 ⟨?_, ?_⟩)
    · simp [suppress, hf.1, i1, i2, i4]
    · have := hf.2
      simpa only [Crosses, suppress, i3, i5, ite_false, mem_insert, hn.2.1, hn.2.2.2, false_or]
        using this

end Config

end Multigraph

end CrownJewels
