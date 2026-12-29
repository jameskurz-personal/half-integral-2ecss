module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic

/-!
# Physical-label multigraphs, cuts and spanning 2-edge-connectivity

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

A multigraph is a finite set of vertices and a finite set of edge *labels*, each with two ends.
Parallel edges are different labels. The orientation `src`/`tgt` is only a naming device: every
notion below is symmetric in the two ends.

`TwoEdgeConnected F` is the textbook notion: the spanning subgraph with edge set `F` is connected,
and stays connected after deleting any one edge of `F`. `twoEdgeConnected_iff_cutTwo` proves that
this is the same as "every proper nonempty cut contains at least two edges of `F`".
-/

@[expose] public section

namespace CrownJewels

/-- A finite multigraph with physical edge labels. -/
structure Multigraph (V E : Type*) where
  verts : Finset V
  edges : Finset E
  src : E → V
  tgt : E → V
  src_mem : ∀ e ∈ edges, src e ∈ verts
  tgt_mem : ∀ e ∈ edges, tgt e ∈ verts

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : Multigraph V E)

/-- The label `e` has ends `u` and `v`. -/
def Joins (e : E) (u v : V) : Prop :=
  (G.src e = u ∧ G.tgt e = v) ∨ (G.src e = v ∧ G.tgt e = u)

/-- Exactly one end of `e` lies in `S`. -/
def Crosses (S : Finset V) (e : E) : Prop := ¬ (G.src e ∈ S ↔ G.tgt e ∈ S)

instance (S : Finset V) : DecidablePred (G.Crosses S) := fun e => by
  unfold Crosses; infer_instance

instance (e : E) (u v : V) : Decidable (G.Joins e u v) := by
  unfold Joins; infer_instance

/-- The edges of `F` with exactly one end in `S`. -/
def cut (F : Finset E) (S : Finset V) : Finset E := F.filter (G.Crosses S)

/-- The degree of a vertex; a loop counts twice. -/
def degree (v : V) : ℕ :=
  (G.edges.filter fun e => G.src e = v).card + (G.edges.filter fun e => G.tgt e = v).card

/-- No label has equal ends. -/
def Loopless : Prop := ∀ e ∈ G.edges, G.src e ≠ G.tgt e

/-- One step along an edge of `F`. -/
def Step (F : Finset E) (u v : V) : Prop := ∃ e ∈ F, G.Joins e u v

/-- The spanning subgraph with edge set `F` is connected. -/
def ConnectedOn (F : Finset E) : Prop :=
  ∀ u ∈ G.verts, ∀ v ∈ G.verts, Relation.ReflTransGen (G.Step F) u v

/-- The spanning subgraph with edge set `F` is connected and has no bridge. -/
def TwoEdgeConnected (F : Finset E) : Prop :=
  G.ConnectedOn F ∧ ∀ e ∈ F, G.ConnectedOn (F.erase e)

/-- Every proper nonempty cut contains at least two edges of `F`. -/
def CutTwo (F : Finset E) : Prop :=
  ∀ S ⊆ G.verts, S.Nonempty → S ≠ G.verts → 2 ≤ (G.cut F S).card

/-- Every proper nonempty cut contains at least three edges. -/
def ThreeEdgeConnected : Prop :=
  ∀ S ⊆ G.verts, S.Nonempty → S ≠ G.verts → 3 ≤ (G.cut G.edges S).card

variable {G}

@[simp] theorem mem_cut {F : Finset E} {S : Finset V} {e : E} :
    e ∈ G.cut F S ↔ e ∈ F ∧ G.Crosses S e := by simp [cut]

theorem cut_mono {F F' : Finset E} (h : F ⊆ F') (S : Finset V) : G.cut F S ⊆ G.cut F' S :=
  Finset.filter_subset_filter _ h

theorem CutTwo.mono {F F' : Finset E} (h : F ⊆ F') (hF : G.CutTwo F) : G.CutTwo F' :=
  fun S h1 h2 h3 => (hF S h1 h2 h3).trans (Finset.card_le_card (cut_mono h S))

theorem Joins.symm {e : E} {u v : V} (h : G.Joins e u v) : G.Joins e v u := by
  unfold Joins at *; tauto

theorem joins_src_tgt (e : E) : G.Joins e (G.src e) (G.tgt e) := Or.inl ⟨rfl, rfl⟩

theorem Joins.crosses {e : E} {u v : V} (h : G.Joins e u v) (S : Finset V) :
    G.Crosses S e ↔ ¬ (u ∈ S ↔ v ∈ S) := by
  unfold Crosses
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · tauto

/-- Complementary shores have the same cut. -/
theorem cut_compl {F : Finset E} (hF : F ⊆ G.edges) (S : Finset V) :
    G.cut F (G.verts \ S) = G.cut F S := by
  ext e
  simp only [mem_cut, Crosses, Finset.mem_sdiff]
  constructor
  · rintro ⟨he, h⟩
    have h1 := G.src_mem e (hF he); have h2 := G.tgt_mem e (hF he)
    exact ⟨he, by tauto⟩
  · rintro ⟨he, h⟩
    have h1 := G.src_mem e (hF he); have h2 := G.tgt_mem e (hF he)
    exact ⟨he, by tauto⟩

theorem card_cut_eq_sum (F : Finset E) (S : Finset V) :
    (G.cut F S).card = ∑ e ∈ F, if G.Crosses S e then 1 else 0 := by
  rw [cut, Finset.card_filter]

/-- In a loopless multigraph the degree is the number of edges leaving the vertex. -/
theorem degree_eq_card_cut (h : G.Loopless) (v : V) :
    G.degree v = (G.cut G.edges {v}).card := by
  rw [degree, card_cut_eq_sum, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have := h e he
  simp only [Crosses, Finset.mem_singleton]
  by_cases h1 : G.src e = v <;> by_cases h2 : G.tgt e = v <;> simp [h1, h2]
  exact this (h1.trans h2.symm)

/-- A walk that leaves `S` uses an edge that leaves `S`. -/
theorem exists_step_leaving {r : V → V → Prop} {u v : V} (h : Relation.ReflTransGen r u v)
    (S : V → Prop) (hu : S u) (hv : ¬ S v) : ∃ a b, r a b ∧ S a ∧ ¬ S b := by
  induction h with
  | refl => exact absurd hu hv
  | @tail b c _ hbc ih =>
    by_cases hb : S b
    · exact ⟨b, c, hbc, hb, hv⟩
    · exact ih hb

/-- Connectivity in terms of cuts. -/
theorem connectedOn_iff {F : Finset E} (hF : F ⊆ G.edges) :
    G.ConnectedOn F ↔ ∀ S ⊆ G.verts, S.Nonempty → S ≠ G.verts → (G.cut F S).Nonempty := by
  classical
  constructor
  · rintro h S hS ⟨u, hu⟩ hne
    obtain ⟨v, hv, hvS⟩ : ∃ v ∈ G.verts, v ∉ S := by
      by_contra hcon; push Not at hcon
      exact hne (Finset.Subset.antisymm hS hcon)
    obtain ⟨a, b, ⟨e, he, hj⟩, ha, hb⟩ :=
      exists_step_leaving (h u (hS hu) v hv) (· ∈ S) hu hvS
    exact ⟨e, by rw [mem_cut, hj.crosses]; exact ⟨he, by tauto⟩⟩
  · intro h u hu v hv
    by_contra hcon
    let S := G.verts.filter fun w => Relation.ReflTransGen (G.Step F) u w
    have huS : u ∈ S := by simp [S, hu, Relation.ReflTransGen.refl]
    have hvS : v ∉ S := by simp [S, hcon]
    obtain ⟨e, he⟩ := h S (Finset.filter_subset _ _) ⟨u, huS⟩ (fun h => hvS (h ▸ hv))
    rw [mem_cut] at he
    have h1 := G.src_mem e (hF he.1); have h2 := G.tgt_mem e (hF he.1)
    apply he.2
    simp only [S, Finset.mem_filter, h1, h2, true_and]
    exact ⟨fun h => h.tail ⟨e, he.1, joins_src_tgt e⟩,
      fun h => h.tail ⟨e, he.1, (joins_src_tgt e).symm⟩⟩

theorem cut_erase (F : Finset E) (S : Finset V) (e : E) :
    G.cut (F.erase e) S = (G.cut F S).erase e := by
  ext f; simp only [mem_cut, Finset.mem_erase]; tauto

/-- Connected and bridgeless is the same as every cut having at least two edges.
-/
theorem twoEdgeConnected_iff_cutTwo {F : Finset E} (hF : F ⊆ G.edges) :
    G.TwoEdgeConnected F ↔ G.CutTwo F := by
  constructor
  · rintro ⟨hc, hb⟩ S h1 h2 h3
    obtain ⟨e, he⟩ := (connectedOn_iff hF).1 hc S h1 h2 h3
    have heF := (mem_cut.1 he).1
    have := (connectedOn_iff ((Finset.erase_subset e F).trans hF)).1 (hb e heF) S h1 h2 h3
    rw [cut_erase] at this
    have hpos := this.card_pos
    rw [Finset.card_erase_of_mem he] at hpos
    omega
  · intro h
    refine ⟨(connectedOn_iff hF).2 fun S h1 h2 h3 => ?_, fun e _ =>
      (connectedOn_iff ((Finset.erase_subset e F).trans hF)).2 fun S h1 h2 h3 => ?_⟩
    · exact Finset.card_pos.1 (by have := h S h1 h2 h3; omega)
    · rw [cut_erase, ← Finset.card_pos]
      have := h S h1 h2 h3
      have := Finset.pred_card_le_card_erase (s := G.cut F S) (a := e)
      omega

end Multigraph

end CrownJewels
