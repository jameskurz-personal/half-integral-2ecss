module

public import CrownJewels.Multigraph
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Basic.Real.Basic

/-!
# Symmetric port laws on doubled cycles

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

`doubledCycle k` is `C_k^{(2)}`: vertices `0,...,k-1`, two parallel edges `(i, false), (i, true)`
from `i` to `i+1` (cyclically), root `0`. A node law is a finite probability law on pairs `(X, D)`:
`X` is the set of edges used once (so `X` is even at every vertex) and `D` is a disjoint set of
doubled edges away from the root, such that `X ∪ D` connects the non-root vertices without using
the root. The load of an edge is `Pr[e ∈ X] + 2 Pr[e ∈ D]`.

Main results.
* `load_lower_bound`, `load_lower_bound_K3`: for root law `U(p₀, p₄)`, two parallel inner edges have
  total load at least `4/3 + (2/3)(p₀ + p₄)`.
* `odd_doubled_cycle_obstruction`: for odd `k ≥ 3`, no nonempty family of port laws that is
  invariant under one 3-cycle of the four ports closes at load `2/3`. The `A₄` and `S₄` versions
  are corollaries. No convexity is assumed.
* `even_doubled_cycle_closes`: for even `k ≥ 4`, the single law `U(0,0)` closes at load `2/3`.
-/

@[expose] public section

namespace CrownJewels.PortLaw

open Finset

/-- The four ports of a vertex: `(false, b)` are the two edges to the previous vertex and
`(true, b)` are the two edges to the next vertex. -/
abbrev Port := Bool × Bool

/-- A port law: a probability law on the even subsets of the four ports. The empty set and the full
set are both allowed. -/
structure Law where
  w : Finset Port → ℝ
  nonneg : ∀ T, 0 ≤ w T
  sum_one : ∑ T, w T = 1
  even : ∀ T, w T ≠ 0 → Even T.card

/-- Rename the ports of a law by the permutation `σ`. -/
def Law.relabel (σ : Equiv.Perm Port) (q : Law) : Law where
  w T := q.w (T.map σ.symm.toEmbedding)
  nonneg T := q.nonneg _
  sum_one := by
    rw [← q.sum_one]
    exact Fintype.sum_equiv (Equiv.finsetCongr σ.symm) _ _ fun T => rfl
  even T h := by simpa using q.even _ h

/-- The `S₄`-symmetric law `U(p₀, p₄)`: the empty set has probability `p₀`, the full set `p₄`, and
each of the six pairs has probability `(1 - p₀ - p₄)/6`. -/
noncomputable def U (p₀ p₄ : ℝ) (h0 : 0 ≤ p₀) (h4 : 0 ≤ p₄) (h : p₀ + p₄ ≤ 1) : Law where
  w T := if T.card = 0 then p₀ else if T.card = 4 then p₄ else
    if T.card = 2 then (1 - p₀ - p₄) / 6 else 0
  nonneg T := by split_ifs <;> linarith
  sum_one := by
    rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun n => if n = 0 then p₀ else
      if n = 4 then p₄ else if n = 2 then (1 - p₀ - p₄) / 6 else (0 : ℝ)), show (univ : Finset Port).card = 4 from rfl]
    simp [Finset.sum_range_succ, Nat.choose]
    ring
  even T := by
    intro hT
    split_ifs at hT with h1 h2 h3
    · simp [h1]
    · rw [h2]; decide
    · rw [h3]; decide
    · exact absurd rfl hT

/-- A node law on a rooted multigraph. -/
structure NodeLaw {V E : Type} [DecidableEq V] [DecidableEq E] (G : Multigraph V E) (r : V) where
  Ω : Type
  [fin : Fintype Ω]
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω, p ω = 1
  /-- The edges used once. -/
  X : Ω → Finset E
  /-- The doubled edges. -/
  D : Ω → Finset E
  sub_X : ∀ ω, X ω ⊆ G.edges
  sub_D : ∀ ω, ∀ e ∈ D ω, e ∈ G.edges ∧ G.src e ≠ r ∧ G.tgt e ≠ r
  disj : ∀ ω, Disjoint (X ω) (D ω)
  even : ∀ ω, ∀ v ∈ G.verts,
    Even (((X ω).filter fun e => G.src e = v).card + ((X ω).filter fun e => G.tgt e = v).card)
  conn : ∀ ω, ∀ u ∈ G.verts, ∀ v ∈ G.verts, u ≠ r → v ≠ r →
    Relation.ReflTransGen (fun a b => a ≠ r ∧ b ≠ r ∧ G.Step (X ω ∪ D ω) a b) u v

attribute [instance] NodeLaw.fin

/-- The load `Pr[e ∈ X] + 2 Pr[e ∈ D]`. -/
noncomputable def NodeLaw.load {V E : Type} [DecidableEq V] [DecidableEq E] {G : Multigraph V E}
    {r : V} (N : NodeLaw G r) (e : E) : ℝ :=
  ∑ ω, N.p ω * ((if e ∈ N.X ω then 1 else 0) + 2 * (if e ∈ N.D ω then 1 else 0))

/-- The doubled cycle `C_k^{(2)}`; `doubledCycle 3` is the doubled triangle. -/
def doubledCycle (k : ℕ) [NeZero k] : Multigraph (Fin k) (Fin k × Bool) where
  verts := univ
  edges := univ
  src e := e.1
  tgt e := e.1 + 1
  src_mem _ _ := mem_univ _
  tgt_mem _ _ := mem_univ _

variable {k : ℕ} [NeZero k]

/-- The edge at port `s` of vertex `v`. -/
def port (v : Fin k) (s : Port) : Fin k × Bool := (if s.1 then v else v - 1, s.2)

/-- The state at `v`: the ports whose edge is used once. -/
def state (X : Finset (Fin k × Bool)) (v : Fin k) : Finset Port := univ.filter fun s => port v s ∈ X

/-- The state at `v` has law `q`. -/
def HasState (N : NodeLaw (doubledCycle k) 0) (v : Fin k) (q : Law) : Prop :=
  ∀ T, (∑ ω, if state (N.X ω) v = T then N.p ω else 0) = q.w T

/-- `K` closes under `C_k^{(2)}` at load `L`: every `q ∈ K` is the root law of a node law in which
edges off the root have load at most `L` and every child state has a law in `K`, up to an arbitrary
naming `σ` of the four ports of that child. -/
def ClosesAt (K : Set Law) (k : ℕ) [NeZero k] (L : ℝ) : Prop :=
  ∀ q ∈ K, ∃ N : NodeLaw (doubledCycle k) 0, HasState N 0 q ∧
    (∀ e : Fin k × Bool, e.1 ≠ 0 → e.1 + 1 ≠ 0 → N.load e ≤ L) ∧
    ∀ v ≠ 0, ∃ q' ∈ K, ∃ σ : Equiv.Perm Port, HasState N v (q'.relabel σ)

/-! ### Counting used edges in a parallel pair -/

/-- The number of used edges in the parallel pair `i`. -/
def x (X : Finset (Fin k × Bool)) (i : Fin k) : ℕ :=
  (if (i, false) ∈ X then 1 else 0) + (if (i, true) ∈ X then 1 else 0)

theorem x_le (X : Finset (Fin k × Bool)) (i : Fin k) : x X i ≤ 2 := by
  unfold x; split_ifs <;> omega

theorem card_src (X : Finset (Fin k × Bool)) (i : Fin k) :
    (X.filter fun e => e.1 = i).card = x X i := by
  have : (X.filter fun e => e.1 = i) = (univ.filter fun b => (i, b) ∈ X).image fun b => (i, b) := by
    ext ⟨j, b⟩
    simp only [mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨b, h, rfl, rfl⟩
    · rintro ⟨b', h, rfl, rfl⟩; exact ⟨h, rfl⟩
  rw [this, card_image_of_injective _ (fun a b h => by simpa using h), card_filter,
    Fintype.sum_bool, x, add_comm]

theorem card_tgt (X : Finset (Fin k × Bool)) (i : Fin k) :
    (X.filter fun e => e.1 + 1 = i).card = x X (i - 1) := by
  rw [← card_src]
  congr 1
  ext e
  simp only [mem_filter, eq_sub_iff_add_eq]

theorem even_pair (N : NodeLaw (doubledCycle k) 0) (ω : N.Ω) (v : Fin k) :
    Even (x (N.X ω) v + x (N.X ω) (v - 1)) := by
  rw [← card_src, ← card_tgt]
  exact N.even ω v (mem_univ v)

theorem last_eq (hk : 2 ≤ k) : (0 - 1 : Fin k) = ⟨k - 1, by omega⟩ := by
  rw [sub_eq_iff_eq_add]
  apply Fin.ext
  have h1 : (1 : Fin k).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  simp [Nat.sub_add_cancel (by omega : 1 ≤ k)]

theorem succ_eq (hk : 2 ≤ k) (n : ℕ) (hn : n + 1 < k) :
    (⟨n, by omega⟩ : Fin k) + 1 = ⟨n + 1, hn⟩ := by
  apply Fin.ext
  have h1 : (1 : Fin k).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  exact Nat.mod_eq_of_lt hn

theorem even_prop (hk : 2 ≤ k) (N : NodeLaw (doubledCycle k) 0) (ω : N.Ω) :
    ∀ n (hn : n < k), Even (x (N.X ω) ⟨n, hn⟩ + x (N.X ω) 0) := by
  intro n
  induction n with
  | zero => intro hn; exact ⟨_, rfl⟩
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := even_pair N ω ⟨n + 1, hn⟩
    rw [← succ_eq hk n hn, add_sub_cancel_right, succ_eq hk n hn] at h2
    rw [Nat.even_iff] at *
    omega

/-- Connectivity off the root needs an edge in every inner parallel pair. -/
theorem inner_pair_used (hk : 2 ≤ k) (N : NodeLaw (doubledCycle k) 0) (ω : N.Ω) (i : Fin k)
    (h0 : i ≠ 0) (h1 : i + 1 ≠ 0) : ∃ b, (i, b) ∈ N.X ω ∪ N.D ω := by
  have hi0 : i.val ≠ 0 := fun h => h0 (Fin.ext (by simpa using h))
  have hik : i.val + 1 < k := by
    by_contra hcon
    apply h1
    have := i.isLt
    have h : i = 0 - 1 := by rw [last_eq hk]; apply Fin.ext; simp; omega
    rw [h]; simp
  have hsucc := succ_eq hk i.val hik
  obtain ⟨a, b, ⟨ha0, hb0, e, he, hj⟩, ha, hb⟩ :=
    Multigraph.exists_step_leaving (N.conn ω i (mem_univ _) (i + 1) (mem_univ _) h0 h1)
      (fun v => v.val ≤ i.val) le_rfl (by
        rw [show i + 1 = ⟨i.val + 1, hik⟩ from hsucc]; simp)
  obtain ⟨j, c⟩ := e
  refine ⟨c, ?_⟩
  suffices h : j = i by rw [← h]; exact he
  have ha0' : a.val ≠ 0 := fun h => ha0 (Fin.ext (by simpa using h))
  have hb0' : b.val ≠ 0 := fun h => hb0 (Fin.ext (by simpa using h))
  have hval : (j.val + 1 < k ∧ (j + 1).val = j.val + 1) ∨ (j + 1).val = 0 := by
    by_cases h : j.val + 1 < k
    · left; exact ⟨h, by rw [show j + 1 = ⟨j.val + 1, h⟩ from succ_eq hk j.val h]⟩
    · right
      have := j.isLt
      have h : j = 0 - 1 := by rw [last_eq hk]; apply Fin.ext; simp; omega
      rw [h]; simp
  simp only [Multigraph.Joins, doubledCycle] at hj
  apply Fin.ext
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hval with h | h <;> omega

/-- The pair of ports towards the previous vertex. -/
def Sprev : Finset Port := {(false, false), (false, true)}
/-- The pair of ports towards the next vertex. -/
def Snext : Finset Port := {(true, false), (true, true)}

theorem x_of_state (X : Finset (Fin k × Bool)) (v : Fin k) :
    x X v = ((state X v).filter fun s => s.1 = true).card ∧
    x X (v - 1) = ((state X v).filter fun s => s.1 = false).card := by
  have h : ∀ (a : Bool), ((state X v).filter fun s => s.1 = a).card
      = (if port v (a, false) ∈ X then 1 else 0) + (if port v (a, true) ∈ X then 1 else 0) := by
    intro a
    rw [state, filter_filter, card_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    cases a <;> simp [add_comm]
  exact ⟨by rw [h]; simp [x, port], by rw [h]; simp [x, port]⟩

theorem hasState_ne_zero {N : NodeLaw (doubledCycle k) 0} {v : Fin k} {q : Law}
    (h : HasState N v q) {ω : N.Ω} (hω : N.p ω ≠ 0) : q.w (state (N.X ω) v) ≠ 0 := by
  rw [← h]
  apply ne_of_gt
  refine Finset.sum_pos' (fun ω' _ => by split_ifs; exacts [N.nonneg _, le_rfl])
    ⟨ω, mem_univ _, ?_⟩
  simp only [ite_true]
  exact lt_of_le_of_ne (N.nonneg ω) (Ne.symm hω)

/-! ### The load bound -/

/-- For every root law, two parallel inner edges have total load at least `1` plus the probability
of the four root states `∅`, `F`, and the two parallel pairs. -/
theorem load_pair_lower (hk : 2 ≤ k) (N : NodeLaw (doubledCycle k) 0) (q : Law)
    (hq : HasState N 0 q) (i : Fin k) (h0 : i ≠ 0) (h1 : i + 1 ≠ 0) :
    1 + (q.w ∅ + q.w univ + q.w Sprev + q.w Snext) ≤ N.load (i, false) + N.load (i, true) := by
  rw [← hq, ← hq, ← hq, ← hq, ← N.sum_one, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, NodeLaw.load, NodeLaw.load,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hp := N.nonneg ω
  obtain ⟨b, hb⟩ := inner_pair_used hk N ω i h0 h1
  have he := even_prop hk N ω i.val i.isLt
  have hx := (x_of_state (N.X ω) 0).1
  generalize hT : state (N.X ω) 0 = T at *
  have hcount : 1 + ((if T = ∅ then 1 else 0) + (if T = univ then 1 else 0) +
      (if T = Sprev then 1 else 0) + (if T = Snext then 1 else 0)) ≤
      ((if (i, false) ∈ N.X ω then 1 else 0) + 2 * (if (i, false) ∈ N.D ω then 1 else 0)) +
      ((if (i, true) ∈ N.X ω then 1 else 0) + 2 * (if (i, true) ∈ N.D ω then 1 else 0)) := by
    have hT2 : ((if T = ∅ then 1 else 0) + (if T = univ then 1 else 0) +
        (if T = Sprev then 1 else 0) + (if T = Snext then 1 else 0)) ≤ 1 ∧
        (((if T = ∅ then 1 else 0) + (if T = univ then 1 else 0) +
        (if T = Sprev then 1 else 0) + (if T = Snext then 1 else 0)) = 1 →
        (T.filter fun s => s.1 = true).card % 2 = 0) := by
      clear hT hx
      revert T; decide +kernel
    rw [Nat.even_iff] at he
    have hxi : x (N.X ω) i =
      (if (i, false) ∈ N.X ω then 1 else 0) + (if (i, true) ∈ N.X ω then 1 else 0) := rfl
    rw [show (⟨i.val, i.isLt⟩ : Fin k) = i from rfl] at he
    simp only [mem_union] at hb
    have hb' : 1 ≤ ((if (i, false) ∈ N.X ω then 1 else 0) + (if (i, false) ∈ N.D ω then 1 else 0)) +
      ((if (i, true) ∈ N.X ω then 1 else 0) + (if (i, true) ∈ N.D ω then 1 else 0)) := by
      cases b <;> rcases hb with hb | hb <;> simp only [hb, ite_true] <;> omega
    omega
  have hcast : (1 : ℝ) + ((if T = ∅ then 1 else 0) + (if T = univ then 1 else 0) +
      (if T = Sprev then 1 else 0) + (if T = Snext then 1 else 0)) ≤
      ((if (i, false) ∈ N.X ω then 1 else 0) + 2 * (if (i, false) ∈ N.D ω then 1 else 0)) +
      ((if (i, true) ∈ N.X ω then 1 else 0) + 2 * (if (i, true) ∈ N.D ω then 1 else 0)) := by
    exact_mod_cast hcount
  have := mul_le_mul_of_nonneg_left hcast hp
  calc _ = N.p ω * (1 + ((if T = ∅ then 1 else 0) + (if T = univ then 1 else 0) +
      (if T = Sprev then 1 else 0) + (if T = Snext then 1 else 0))) := by
        simp only [mul_add, mul_ite, mul_one, mul_zero]
    _ ≤ _ := this
    _ = _ := by ring

/-- **Load bound.** If the root law is `U(p₀, p₄)`, then two parallel inner edges of any doubled
cycle have total load at least `4/3 + (2/3)(p₀ + p₄)`. -/
theorem load_lower_bound (hk : 2 ≤ k) (N : NodeLaw (doubledCycle k) 0) {p₀ p₄ : ℝ} (h0 : 0 ≤ p₀)
    (h4 : 0 ≤ p₄) (h : p₀ + p₄ ≤ 1) (hq : HasState N 0 (U p₀ p₄ h0 h4 h)) (i : Fin k)
    (hi : i ≠ 0) (hi' : i + 1 ≠ 0) :
    4 / 3 + 2 / 3 * (p₀ + p₄) ≤ N.load (i, false) + N.load (i, true) := by
  refine le_trans (le_of_eq ?_) (load_pair_lower hk N _ hq i hi hi')
  simp only [U]
  rw [show (∅ : Finset Port).card = 0 from rfl, show (univ : Finset Port).card = 4 from rfl,
    show Sprev.card = 2 from rfl, show Snext.card = 2 from rfl]
  norm_num
  ring

/-- **The doubled triangle.** With root `0`, the children are `1` and `2`, and the inner edges
between them are `m = (1, false)` and `n = (1, true)`. -/
theorem load_lower_bound_K3 (N : NodeLaw (doubledCycle 3) 0) {p₀ p₄ : ℝ} (h0 : 0 ≤ p₀)
    (h4 : 0 ≤ p₄) (h : p₀ + p₄ ≤ 1) (hq : HasState N 0 (U p₀ p₄ h0 h4 h)) :
    4 / 3 + 2 / 3 * (p₀ + p₄) ≤ N.load (1, false) + N.load (1, true) :=
  load_lower_bound (by norm_num) N h0 h4 h hq 1 (by decide) (by decide)

/-- Load at most `2/3` on both inner edges forces the root law `U(0, 0)`. -/
theorem root_law_forced (N : NodeLaw (doubledCycle 3) 0) {p₀ p₄ : ℝ} (h0 : 0 ≤ p₀)
    (h4 : 0 ≤ p₄) (h : p₀ + p₄ ≤ 1) (hq : HasState N 0 (U p₀ p₄ h0 h4 h))
    (hm : N.load (1, false) ≤ 2 / 3) (hn : N.load (1, true) ≤ 2 / 3) : p₀ = 0 ∧ p₄ = 0 := by
  have := load_lower_bound_K3 N h0 h4 h hq
  constructor <;> linarith

/-! ### No symmetric family closes under an odd doubled cycle -/

/-- A 3-cycle of the ports that fixes `(false, false)`. -/
def rot : Equiv.Perm Port :=
  Equiv.swap (false, true) (true, false) * Equiv.swap (true, false) (true, true)

theorem rot_mem_alternating : rot ∈ alternatingGroup Port := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide +kernel

theorem relabel_empty (σ : Equiv.Perm Port) (q : Law) : (q.relabel σ).w ∅ = q.w ∅ := by
  simp [Law.relabel]

theorem relabel_univ (σ : Equiv.Perm Port) (q : Law) : (q.relabel σ).w univ = q.w univ := by
  simp [Law.relabel]

/-- The three rotations carry the two parallel pairs to all six pairs. -/
theorem rot_sum (q : Law) :
    q.w ∅ + q.w univ + (q.w Sprev + q.w Snext)
      + ((q.relabel rot).w Sprev + (q.relabel rot).w Snext)
      + (((q.relabel rot).relabel rot).w Sprev + ((q.relabel rot).relabel rot).w Snext) = 1 := by
  have h1 : ∑ T, q.w T = ∑ T ∈ univ.filter (fun T : Finset Port => Even T.card), q.w T := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with h
    · rfl
    · by_contra h'; exact h (q.even T h')
  have h2 : univ.filter (fun T : Finset Port => Even T.card) =
      {∅, univ, Sprev, Snext, Sprev.map rot.symm.toEmbedding, Snext.map rot.symm.toEmbedding,
        (Sprev.map rot.symm.toEmbedding).map rot.symm.toEmbedding,
        (Snext.map rot.symm.toEmbedding).map rot.symm.toEmbedding} := by decide +kernel
  rw [← q.sum_one, h1, h2]
  repeat rw [Finset.sum_insert (by decide +kernel)]
  rw [Finset.sum_singleton]
  simp only [Law.relabel]
  ring

theorem closed_family_no_extremes {K : Set Law} (hk : 3 ≤ k) {L : ℝ} (hL : L ≤ 2 / 3)
    (hK : ∀ q ∈ K, q.relabel rot ∈ K) (hcl : ClosesAt K k L) :
    ∀ q ∈ K, q.w ∅ = 0 ∧ q.w univ = 0 := by
  have h1 : (⟨1, by omega⟩ : Fin k) ≠ 0 := fun h => by simpa using congrArg Fin.val h
  have h2 : (⟨1, by omega⟩ : Fin k) + 1 ≠ 0 := by
    rw [succ_eq (by omega) 1 (by omega)]; exact fun h => by simpa using congrArg Fin.val h
  have key : ∀ q ∈ K, q.w ∅ + q.w univ + q.w Sprev + q.w Snext ≤ 1 / 3 := by
    intro q hq
    obtain ⟨N, hN, hl, -⟩ := hcl q hq
    have := load_pair_lower (by omega) N q hN _ h1 h2
    have a := hl (⟨1, by omega⟩, false) h1 h2
    have b := hl (⟨1, by omega⟩, true) h1 h2
    linarith
  intro q hq
  have a := key q hq
  have b := key _ (hK q hq)
  have c := key _ (hK _ (hK q hq))
  simp only [relabel_empty, relabel_univ] at b c
  have d := rot_sum q
  have e := q.nonneg ∅
  have f := q.nonneg univ
  constructor <;> linarith

/-- **Odd doubled cycles.** For odd `k ≥ 3`, no nonempty family of port laws that is invariant
under a single 3-cycle of the ports closes under `C_k^{(2)}` at load at most `2/3`. Convexity is not
assumed, and each child may name its ports freely. -/
theorem odd_doubled_cycle_obstruction (hk : 3 ≤ k) (hodd : Odd k) {L : ℝ} (hL : L ≤ 2 / 3)
    {K : Set Law} (hne : K.Nonempty) (hK : ∀ q ∈ K, q.relabel rot ∈ K) : ¬ ClosesAt K k L := by
  intro hcl
  have hext := closed_family_no_extremes hk hL hK hcl
  obtain ⟨q, hq, hpos⟩ : ∃ q ∈ K, q.w Sprev ≠ 0 ∨ q.w Snext ≠ 0 := by
    obtain ⟨q, hq⟩ := hne
    by_contra hcon
    push Not at hcon
    have a := hcon q hq
    have b := hcon _ (hK q hq)
    have c := hcon _ (hK _ (hK q hq))
    have d := rot_sum q
    have e := hext q hq
    rw [a.1, a.2, b.1, b.2, c.1, c.2, e.1, e.2] at d
    norm_num at d
  obtain ⟨N, hN, -, hch⟩ := hcl q hq
  -- an outcome whose root state is one of the two parallel pairs
  obtain ⟨ω, hω, hroot⟩ : ∃ ω, N.p ω ≠ 0 ∧ (state (N.X ω) 0 = Sprev ∨ state (N.X ω) 0 = Snext) := by
    by_contra hcon
    push Not at hcon
    rcases hpos with h | h <;> apply h <;> rw [← hN] <;> refine Finset.sum_eq_zero fun ω _ => ?_
    · split_ifs with h'
      · by_contra hp; exact (hcon ω hp).1 h'
      · rfl
    · split_ifs with h'
      · by_contra hp; exact (hcon ω hp).2 h'
      · rfl
  have hxr := x_of_state (N.X ω) 0
  have hr : (x (N.X ω) 0 = 0 ∧ x (N.X ω) (0 - 1) = 2) ∨
      (x (N.X ω) 0 = 2 ∧ x (N.X ω) (0 - 1) = 0) := by
    rcases hroot with h | h <;> rw [h] at hxr
    · left; exact ⟨hxr.1.trans (by decide), hxr.2.trans (by decide)⟩
    · right; exact ⟨hxr.1.trans (by decide), hxr.2.trans (by decide)⟩
  -- every child state has exactly two ports
  have hchild : ∀ v ≠ 0, x (N.X ω) v + x (N.X ω) (v - 1) = 2 := by
    intro v hv
    obtain ⟨q', hq', σ, hσ⟩ := hch v hv
    have h1 := hasState_ne_zero hσ hω
    have h2 := (hext q' hq')
    rw [← relabel_empty σ, ← relabel_univ σ] at h2
    have h3 : state (N.X ω) v ≠ ∅ := fun h => h1 (h ▸ h2.1)
    have h4 : state (N.X ω) v ≠ univ := fun h => h1 (h ▸ h2.2)
    have h5 := even_pair N ω v
    have h6 := x_of_state (N.X ω) v
    rw [h6.1, h6.2] at h5 ⊢
    generalize state (N.X ω) v = T at *
    clear h6 h1 hxr
    revert T; decide +kernel
  have halt : ∀ n (hn : n < k), x (N.X ω) ⟨n, hn⟩ =
      if Even n then x (N.X ω) 0 else 2 - x (N.X ω) 0 := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hchild ⟨n + 1, hn⟩ (fun h => by simpa using congrArg Fin.val h)
      rw [← succ_eq (by omega) n hn, add_sub_cancel_right, succ_eq (by omega) n hn] at h2
      have h3 := x_le (N.X ω) 0
      have h4 := @Nat.even_add_one n
      split_ifs at h1 ⊢ <;> first | omega | (exfalso; tauto)
  have hl := halt (k - 1) (by omega)
  rw [ite_eq_left (Nat.Odd.sub_odd hodd odd_one), ← last_eq (by omega)] at hl
  omega

/-- The same for `A₄`-invariant families. -/
theorem odd_doubled_cycle_obstruction_A4 (hk : 3 ≤ k) (hodd : Odd k) {K : Set Law}
    (hne : K.Nonempty) (hK : ∀ σ ∈ alternatingGroup Port, ∀ q ∈ K, q.relabel σ ∈ K) :
    ¬ ClosesAt K k (2 / 3) :=
  odd_doubled_cycle_obstruction hk hodd le_rfl hne (hK rot rot_mem_alternating)

/-- The same for `S₄`-invariant families. -/
theorem odd_doubled_cycle_obstruction_S4 (hk : 3 ≤ k) (hodd : Odd k) {K : Set Law}
    (hne : K.Nonempty) (hK : ∀ σ : Equiv.Perm Port, ∀ q ∈ K, q.relabel σ ∈ K) :
    ¬ ClosesAt K k (2 / 3) :=
  odd_doubled_cycle_obstruction hk hodd le_rfl hne (hK rot)

/-- The doubled triangle, `A₄` version. -/
theorem doubled_triangle_obstruction {K : Set Law} (hne : K.Nonempty)
    (hK : ∀ σ ∈ alternatingGroup Port, ∀ q ∈ K, q.relabel σ ∈ K) : ¬ ClosesAt K 3 (2 / 3) :=
  odd_doubled_cycle_obstruction_A4 le_rfl (by decide) hne hK

/-! ### Even doubled cycles close -/

/-- The bit used at pair `i`: one fair bit for even pairs and one for odd pairs. -/
def bit (a b : Bool) (i : Fin k) : Bool := if Even i.val then a else b

/-- The used edges. Outcome `(none, a, b)` uses one edge of every pair; outcome `(some c, a, b)` uses
both edges of every second pair. -/
def evenX (ω : Option Bool × Bool × Bool) : Finset (Fin k × Bool) :=
  univ.filter fun e => (ω.1 = none ∧ e.2 = bit ω.2.1 ω.2.2 e.1) ∨
    ω.1 = some (decide (Even e.1.val))

/-- The doubled edges: one edge in every unused inner pair. -/
def evenD (ω : Option Bool × Bool × Bool) : Finset (Fin k × Bool) :=
  univ.filter fun e => ω.1 = some (!decide (Even e.1.val)) ∧ e.2 = bit ω.2.1 ω.2.2 e.1 ∧
    e.1 ≠ 0 ∧ e.1 + 1 ≠ 0

theorem parity_succ (hk : 2 ≤ k) (he : Even k) (u : Fin k) :
    Even (u + 1).val ↔ ¬ Even u.val := by
  by_cases h : u.val + 1 < k
  · rw [show u + 1 = ⟨u.val + 1, h⟩ from succ_eq hk u.val h, Nat.even_add_one]
  · have := u.isLt
    have h' : u = 0 - 1 := by rw [last_eq hk]; apply Fin.ext; simp; omega
    have h3 : u.val = k - 1 := by omega
    have h4 : (u + 1).val = 0 := by rw [h']; simp
    rw [h3, h4]
    obtain ⟨j, hj⟩ := he
    exact ⟨fun _ => by rintro ⟨a, ha⟩; omega, fun _ => ⟨0, rfl⟩⟩

/-- The state at a vertex depends only on the parity `c` of the vertex. -/
def evenState (c : Bool) (ω : Option Bool × Bool × Bool) : Finset Port :=
  univ.filter fun s => (ω.1 = none ∧ s.2 = if s.1 = c then ω.2.1 else ω.2.2) ∨
    ω.1 = some (decide (s.1 = c))

theorem state_evenX (hk : 2 ≤ k) (he : Even k) (ω : Option Bool × Bool × Bool) (v : Fin k) :
    state (evenX ω) v = evenState (decide (Even v.val)) ω := by
  have hp := parity_succ hk he (v - 1)
  rw [sub_add_cancel] at hp
  obtain ⟨t, a, b⟩ := ω
  ext ⟨s, c⟩
  simp only [state, evenX, evenState, port, bit, mem_filter, mem_univ, true_and]
  by_cases hv : Even v.val
  · have hv' : ¬ Even (v - 1).val := hp.1 hv
    cases t <;> cases s <;> simp [hv, hv']
  · have hv' : Even (v - 1).val := by by_contra h; exact hv (hp.2 h)
    cases t <;> cases s <;> simp [hv, hv']

/-- The weights: `1/6` for each outcome with `none`, and `1/24` for the others. -/
noncomputable def evenP (ω : Option Bool × Bool × Bool) : ℝ :=
  ((if ω.1 = none then 4 else 1 : ℕ) : ℝ) / 24

theorem evenState_law (c : Bool) (T : Finset Port) :
    (∑ ω, if evenState c ω = T then evenP ω else 0) =
      (U 0 0 le_rfl le_rfl (by norm_num)).w T := by
  have h : (∑ ω, if evenState c ω = T then (if ω.1 = none then 4 else 1 : ℕ) else 0)
      = if T.card = 2 then 4 else 0 := by
    revert c T; decide +kernel
  have h' : (∑ ω, if evenState c ω = T then ((if ω.1 = none then 4 else 1 : ℕ) : ℝ) else 0)
      = if T.card = 2 then 4 else 0 := by exact_mod_cast h
  have h2 : (∑ ω, if evenState c ω = T then evenP ω else 0)
      = (∑ ω, if evenState c ω = T then ((if ω.1 = none then 4 else 1 : ℕ) : ℝ) else 0) / 24 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp [evenP, *]
  rw [h2, h']
  simp only [U]
  split_ifs <;> first | omega | norm_num

/-- The explicit node law on an even doubled cycle. -/
noncomputable def evenLaw (hk : 4 ≤ k) (he : Even k) : NodeLaw (doubledCycle k) 0 where
  Ω := Option Bool × Bool × Bool
  p := evenP
  nonneg ω := by unfold evenP; positivity
  sum_one := by
    have h : (∑ ω : Option Bool × Bool × Bool, (if ω.1 = none then 4 else 1 : ℕ)) = 24 := by
      decide +kernel
    unfold evenP
    rw [← Finset.sum_div, ← Nat.cast_sum, h]; norm_num
  X := evenX
  D := evenD
  sub_X _ := subset_univ _
  sub_D ω e h := by
    simp only [evenD, mem_filter, mem_univ, true_and] at h
    exact ⟨mem_univ _, h.2.2.1, h.2.2.2⟩
  disj ω := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [evenD, evenX, mem_filter, mem_univ, true_and] at h1 h2
    rw [h2.1] at h1
    simp at h1
  even ω v _ := by
    change Even (((evenX ω).filter fun e => e.1 = v).card +
      ((evenX ω).filter fun e => e.1 + 1 = v).card)
    rw [card_src, card_tgt, (x_of_state _ v).1, (x_of_state _ v).2, state_evenX (by omega) he]
    generalize decide (Even v.val) = c
    revert c ω; decide +kernel
  conn ω := by
    set R := fun a b : Fin k => a ≠ 0 ∧ b ≠ 0 ∧
      (doubledCycle k).Step (evenX ω ∪ evenD ω) a b with hR
    have hsymm : ∀ a b, R a b → R b a := by
      rintro a b ⟨h1, h2, e, he, hj⟩; exact ⟨h2, h1, e, he, hj.symm⟩
    have hpair : ∀ i : Fin k, i ≠ 0 → i + 1 ≠ 0 → R i (i + 1) := by
      intro i h0 h1
      refine ⟨h0, h1, ?_⟩
      obtain ⟨t, a, b⟩ := ω
      refine ⟨(i, bit a b i), ?_, Or.inl ⟨rfl, rfl⟩⟩
      simp only [mem_union, evenX, evenD, mem_filter, mem_univ, true_and]
      rcases t with - | c
      · simp
      · simp only [h0, h1, ne_eq, not_false_eq_true, and_true]
        cases c <;> by_cases hi : Even i.val <;> simp [hi]
    have hreach : ∀ n (hn : n + 1 < k),
        Relation.ReflTransGen R ⟨1, by omega⟩ ⟨n + 1, hn⟩ := by
      intro n
      induction n with
      | zero => intro hn; exact .refl
      | succ n ih =>
        intro hn
        refine (ih (by omega)).tail ?_
        have h := succ_eq (by omega : 2 ≤ k) (n + 1) hn
        rw [← h]
        refine hpair _ (fun h => by simpa using congrArg Fin.val h) ?_
        rw [h]; exact fun h => by simpa using congrArg Fin.val h
    have hfrom : ∀ u : Fin k, u ≠ 0 → Relation.ReflTransGen R ⟨1, by omega⟩ u := by
      intro u hu
      have hu0 : u.val ≠ 0 := fun h => hu (Fin.ext (by simpa using h))
      have hlt := u.isLt
      have := hreach (u.val - 1) (by omega)
      rwa [show (⟨u.val - 1 + 1, by omega⟩ : Fin k) = u from Fin.ext (by simp; omega)] at this
    intro u _ v _ hu hv
    have : Std.Symm R := ⟨hsymm⟩
    exact ((Relation.ReflTransGen.stdSymm (r := R)).symm _ _ (hfrom u hu)).trans (hfrom v hv)

/-- **Even doubled cycles.** For even `k ≥ 4`, the single law `U(0, 0)` closes under `C_k^{(2)}` at
load `2/3`, with the natural naming of ports at every child. -/
theorem even_doubled_cycle_closes (hk : 4 ≤ k) (he : Even k) :
    ∃ N : NodeLaw (doubledCycle k) 0,
      (∀ v, HasState N v (U 0 0 le_rfl le_rfl (by norm_num))) ∧
      ∀ e : Fin k × Bool, e.1 ≠ 0 → e.1 + 1 ≠ 0 → N.load e = 2 / 3 := by
  refine ⟨evenLaw hk he, fun v T => ?_, fun e h0 h1 => ?_⟩
  · rw [← evenState_law (decide (Even v.val)) T]
    exact Finset.sum_congr rfl fun ω _ =>
      congrArg (fun S => if S = T then evenP ω else 0) (state_evenX (by omega : 2 ≤ k) he ω v)
  · obtain ⟨i, c⟩ := e
    have h : ∀ d c : Bool, (∑ ω : Option Bool × Bool × Bool, (if ω.1 = none then 4 else 1 : ℕ) *
        ((if (ω.1 = none ∧ c = if d then ω.2.1 else ω.2.2) ∨ ω.1 = some d then 1 else 0) + 2 *
          (if ω.1 = some (!d) ∧ c = if d then ω.2.1 else ω.2.2 then 1 else 0))) = 16 := by
      decide +kernel
    have h' := h (decide (Even i.val)) c
    have h2 : (evenLaw hk he).load (i, c) = ((16 : ℕ) : ℝ) / 24 := by
      rw [← h', Nat.cast_sum, Finset.sum_div, NodeLaw.load]
      have m1 : ∀ ω : Option Bool × Bool × Bool, (i, c) ∈ evenX ω ↔
          (ω.1 = none ∧ c = if decide (Even i.val) then ω.2.1 else ω.2.2) ∨
            ω.1 = some (decide (Even i.val)) := fun ω => by
        rw [evenX, mem_filter]; simp [bit]
      have m2 : ∀ ω : Option Bool × Bool × Bool, (i, c) ∈ evenD ω ↔
          ω.1 = some (!decide (Even i.val)) ∧
            c = if decide (Even i.val) then ω.2.1 else ω.2.2 := fun ω => by
        simp only [ne_eq] at h0 h1
        rw [evenD, mem_filter]; simp [bit, h0, h1]
      have hω : ∀ ω : Option Bool × Bool × Bool, evenP ω *
          ((if (i, c) ∈ evenX ω then 1 else 0) + 2 * (if (i, c) ∈ evenD ω then 1 else 0)) =
          (((if ω.1 = none then 4 else 1 : ℕ) *
            ((if (ω.1 = none ∧ c = if decide (Even i.val) then ω.2.1 else ω.2.2) ∨
              ω.1 = some (decide (Even i.val)) then 1 else 0) + 2 *
            (if ω.1 = some (!decide (Even i.val)) ∧
              c = if decide (Even i.val) then ω.2.1 else ω.2.2 then 1 else 0)) : ℕ) : ℝ) / 24 := by
        intro ω
        rw [if_congr (m1 ω) rfl rfl, if_congr (m2 ω) rfl rfl, evenP]
        push_cast
        ring
      exact Finset.sum_congr rfl fun ω _ => hω ω
    rw [h2]; norm_num

/-- The even case in the language of `ClosesAt`: the family `{U(0,0)}`, which is `S₄`-invariant. -/
theorem even_doubled_cycle_closesAt (hk : 4 ≤ k) (he : Even k) :
    ClosesAt {U 0 0 le_rfl le_rfl (by norm_num)} k (2 / 3) := by
  rintro q rfl
  obtain ⟨N, h1, h2⟩ := even_doubled_cycle_closes hk he
  refine ⟨N, h1 0, fun e a b => (h2 e a b).le, fun v _ => ⟨_, rfl, 1, ?_⟩⟩
  intro T
  rw [h1 v T]
  simp [Law.relabel, U]

/-- The dichotomy for the doubled cycles at load `2/3`: some nonempty `A₄`-invariant family closes
under `C_k^{(2)}` exactly when `k` is even. -/
theorem doubled_cycle_dichotomy (hk : 3 ≤ k) :
    (∃ K : Set Law, K.Nonempty ∧ (∀ σ ∈ alternatingGroup Port, ∀ q ∈ K, q.relabel σ ∈ K) ∧
      ClosesAt K k (2 / 3)) ↔ Even k := by
  constructor
  · rintro ⟨K, h1, h2, h3⟩
    by_contra h
    exact odd_doubled_cycle_obstruction_A4 hk (Nat.not_even_iff_odd.1 h) h1 h2 h3
  · intro h
    refine ⟨{U 0 0 le_rfl le_rfl (by norm_num)}, ⟨_, rfl⟩, ?_, even_doubled_cycle_closesAt ?_ h⟩
    · rintro σ - q rfl
      simp [Law.relabel, U]
    · obtain ⟨m, rfl⟩ := h; omega

/-! ### The bound on the doubled triangle is attained -/

/-- Used edges for the extremal law on the doubled triangle. -/
def triX (ω : Option Bool × Bool × Bool) : Finset (Fin 3 × Bool) :=
  match ω with
  | (none, a, b) => {(0, a), (1, a), (2, b)}
  | (some true, _, _) => {(0, false), (0, true)}
  | (some false, _, _) => {(2, false), (2, true)}

/-- Doubled edges for the extremal law on the doubled triangle. -/
def triD (ω : Option Bool × Bool × Bool) : Finset (Fin 3 × Bool) :=
  match ω with
  | (none, _, _) => ∅
  | (some _, a, _) => {(1, a)}

/-- The extremal law on the doubled triangle. -/
noncomputable def triLaw : NodeLaw (doubledCycle 3) 0 where
  Ω := Option Bool × Bool × Bool
  p := evenP
  nonneg ω := by unfold evenP; positivity
  sum_one := by
    have h : (∑ ω : Option Bool × Bool × Bool, (if ω.1 = none then 4 else 1 : ℕ)) = 24 := by
      decide +kernel
    unfold evenP
    rw [← Finset.sum_div, ← Nat.cast_sum, h]; norm_num
  X := triX
  D := triD
  sub_X _ := subset_univ _
  sub_D := by decide +kernel
  disj := by decide +kernel
  even := by decide +kernel
  conn ω := by
    have h : (1, ω.2.1) ∈ triX ω ∪ triD ω := by revert ω; decide +kernel
    have h12 : (doubledCycle 3).Step (triX ω ∪ triD ω) 1 2 := ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    have h21 : (doubledCycle 3).Step (triX ω ∪ triD ω) 2 1 := ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
    intro u _ v _ hu hv
    fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl hu
      | exact absurd rfl hv
      | exact .refl
      | exact .single ⟨by decide, by decide, h12⟩
      | exact .single ⟨by decide, by decide, h21⟩

/-- The load bound on the doubled triangle is attained at `U(0, 0)`: both inner edges have load
exactly `2/3`. So the obstruction comes from the child states and not from the load alone. -/
theorem load_lower_bound_K3_sharp : HasState triLaw 0 (U 0 0 le_rfl le_rfl (by norm_num)) ∧
    ∀ b, triLaw.load (1, b) = 2 / 3 := by
  constructor
  · intro T
    have h : (∑ ω, if state (triX ω) 0 = T then (if ω.1 = none then 4 else 1 : ℕ) else 0)
        = if T.card = 2 then 4 else 0 := by
      revert T; decide +kernel
    have h2 : (∑ ω, if state (triX ω) 0 = T then evenP ω else 0)
        = ((∑ ω, if state (triX ω) 0 = T then (if ω.1 = none then 4 else 1 : ℕ) else 0 : ℕ) : ℝ)
          / 24 := by
      rw [Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp [evenP, *]
    refine h2.trans ?_
    rw [h]
    simp only [U]
    split_ifs <;> first | omega | norm_num
  · intro b
    have h : (∑ ω : Option Bool × Bool × Bool, (if ω.1 = none then 4 else 1 : ℕ) *
        ((if (1, b) ∈ triX ω then 1 else 0) + 2 * (if (1, b) ∈ triD ω then 1 else 0))) = 16 := by
      revert b; decide +kernel
    have h2 : triLaw.load (1, b) = ((16 : ℕ) : ℝ) / 24 := by
      rw [← h, Nat.cast_sum, Finset.sum_div, NodeLaw.load]
      have hω : ∀ ω : Option Bool × Bool × Bool, evenP ω *
          ((if (1, b) ∈ triX ω then 1 else 0) + 2 * (if (1, b) ∈ triD ω then 1 else 0)) =
          (((if ω.1 = none then 4 else 1 : ℕ) * ((if (1, b) ∈ triX ω then 1 else 0) +
            2 * (if (1, b) ∈ triD ω then 1 else 0)) : ℕ) : ℝ) / 24 := by
        intro ω
        rw [evenP]; push_cast; ring
      exact Finset.sum_congr rfl fun ω _ => hω ω
    rw [h2]; norm_num

end CrownJewels.PortLaw
