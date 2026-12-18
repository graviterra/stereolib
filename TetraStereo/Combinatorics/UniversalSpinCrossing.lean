import TetraStereo.KernelOnly
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Chronological ties among the lowest fixed-spin sectors

Let E i t be the lowest energy at parameter t in symmetry sector i of
one fixed total spin S. The labels and the family of sectors are fixed.
All the results below apply to arbitrary continuous real energy functions
on an interval. They require no simplicity of eigenvalues within a sector.

When different sectors uniquely win at the endpoints, the initial label
reaches the final one by a chain of ties for lowest energy at S. Each
edge occurs at the last appearance of its source and its target wins
again later. Hence consecutive tie times strictly increase. This works
even in the presence of intervals of coexistence or infinitely many ties.

If the global ground energy lies strictly below the spin-S minimum
throughout the open interval, every edge is an excited tie. Loss of S
at just one intermediate parameter does not imply that conclusion.
-/

namespace TetraStereo.Combinatorics.SpinCrossing
open Set Relation

variable {ι : Type*} {E : ι → ℝ → ℝ} {a b t u : ℝ} {i j k : ι}

/-- An inclusive minimum over all the symmetry sectors at the chosen spin. -/
def Wins (E : ι → ℝ → ℝ) (i : ι) (t : ℝ) := ∀ j, E i t ≤ E j t

/-- Only the sector is required to be unique. -/
def Sole (E : ι → ℝ → ℝ) (i : ι) (t : ℝ) :=
  Wins E i t ∧ ∀ j, Wins E j t → j = i

/-- Sector i leaves the minimum for the last time at t. Sector j shares
the minimum there and attains it at a strictly later parameter as well. -/
def ExitAt (E : ι → ℝ → ℝ) (a b : ℝ) (i j : ι) (t : ℝ) : Prop :=
  t ∈ Ioo a b ∧ Wins E i t ∧ Wins E j t ∧
  (∀ v ∈ Ioc t b, ¬ Wins E i v) ∧ ∃ v ∈ Ioc t b, Wins E j v

def Step (E : ι → ℝ → ℝ) (a b : ℝ) (i j : ι) : Prop :=
  ∃ t, ExitAt E a b i j t

theorem ExitAt.distinct (h : ExitAt E a b i j t) : i ≠ j := by
  obtain ⟨v,hv,w⟩ := h.2.2.2.2
  rintro rfl
  exact h.2.2.2.1 v hv w

theorem ExitAt.equal (h : ExitAt E a b i j t) : E i t = E j t :=
  le_antisymm (h.2.1 j) (h.2.2.1 i)

theorem ExitAt.ordered (h : ExitAt E a b i j t) (g : ExitAt E a b j k u) :
    t < u := by
  obtain ⟨v,hv,w⟩ := h.2.2.2.2
  exact hv.1.trans_le (le_of_not_gt fun ug => g.2.2.2.1 v ⟨ug,hv.2⟩ w)

variable [Finite ι]

private theorem closed_winners (h : ∀ i, ContinuousOn (E i) (Icc a b)) (p : ι → Prop) :
    IsClosed {t ∈ Icc a b | ∃ i, p i ∧ Wins E i t} := by
  have eq : {t ∈ Icc a b | ∃ i, p i ∧ Wins E i t} =
      ⋃ i : {i // p i}, ⋂ j, {t ∈ Icc a b | E i.1 t ≤ E j t} := by
    ext t
    constructor
    · rintro ⟨ht,i,pi,hi⟩
      exact mem_iUnion.mpr ⟨⟨i,pi⟩, mem_iInter.mpr fun j => ⟨ht,hi j⟩⟩
    · intro ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      exact ⟨(mem_iInter.mp hi i.1).1,i.1,i.2,fun j => (mem_iInter.mp hi j).2⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_iInter fun j => isClosed_Icc.isClosed_le (h i.1) (h j)

/-- Reachability follows by taking the latest parameter with a reachable
winner. If that time were earlier than b, a sector winning again later
would share the minimum there, contradicting maximality. -/
theorem chain_between_sets (h : ∀ i, ContinuousOn (E i) (Icc a b)) (ab : a < b)
    (hi : Wins E i a) :
    ∃ x y, Wins E x a ∧ Wins E y b ∧ ReflTransGen (Step E a b) x y := by
  let p := fun l => ∃ x, Wins E x a ∧ ReflTransGen (Step E a b) x l
  let s := {v ∈ Icc a b | ∃ k, p k ∧ Wins E k v}
  have sc : IsCompact s :=
    isCompact_Icc.of_isClosed_subset (closed_winners h p) (fun _ hv => hv.1)
  have as : a ∈ s := ⟨⟨le_rfl,ab.le⟩,i,⟨i,hi,.refl⟩,hi⟩
  obtain ⟨t,⟨ht,k,rk,wk⟩,mx⟩ := sc.exists_isMaxOn ⟨a,as⟩ continuousOn_id
  have last : ∀ v ∈ Ioc t b, ∀ l, p l → ¬ Wins E l v := by
    intro v hv l rl wl
    exact hv.1.not_ge (isMaxOn_iff.mp mx v ⟨⟨ht.1.trans hv.1.le,hv.2⟩,l,rl,wl⟩)
  rcases ht.2.eq_or_lt with e|tb
  · subst t
    obtain ⟨x,wx,xk⟩ := rk
    exact ⟨x,k,wx,wk,xk⟩
  let q := fun l => ∃ v ∈ Ioc t b, Wins E l v
  have later : Ioc t b ⊆ {v ∈ Icc a b | ∃ l, q l ∧ Wins E l v} := by
    intro v hv
    obtain ⟨l,_,wl⟩ := Set.exists_min_image (univ : Set ι) (fun l => E l v)
      (Set.finite_univ) ⟨i,mem_univ _⟩
    have win : Wins E l v := fun m => wl m (mem_univ _)
    exact ⟨⟨ht.1.trans hv.1.le,hv.2⟩,l,⟨v,hv,win⟩,win⟩
  have cover := closure_minimal later (closed_winners h q)
  rw [closure_Ioc tb.ne] at cover
  obtain ⟨_,l,⟨v,hv,wv⟩,wl⟩ := cover (left_mem_Icc.mpr tb.le)
  have at' : a < t := ht.1.lt_of_ne fun e => by
    subst t
    exact last v hv l ⟨l,wl,.refl⟩ wv
  have step : Step E a b k l :=
    ⟨t,⟨at',tb⟩,wk,wl,(fun v h' => last v h' k rk),v,hv,wv⟩
  obtain ⟨x,wx,xk⟩ := rk
  exact False.elim (last v hv l ⟨x,wx,xk.tail step⟩ wv)

theorem chain (h : ∀ i, ContinuousOn (E i) (Icc a b)) (ab : a < b)
    (hi : Sole E i a) (hj : Sole E j b) :
    ReflTransGen (Step E a b) i j := by
  obtain ⟨x,y,wx,wy,r⟩ := chain_between_sets h ab hi.1
  rwa [← hi.2 x wx, ← hj.2 y wy]

/-- Every cut separating the initial and final winner sets has an oriented
crossing for lowest energy, regardless of degeneracy at the endpoints. -/
theorem cross_cut (h : ∀ i, ContinuousOn (E i) (Icc a b)) (ab : a < b)
    (hi : Wins E i a) (p : ι → Prop)
    (left : ∀ l, Wins E l a → p l) (right : ∀ l, Wins E l b → ¬p l) :
    ∃ x y t, ExitAt E a b x y t ∧ p x ∧ ¬p y := by
  obtain ⟨x,y,wx,wy,r⟩ := chain_between_sets h ab hi
  by_contra no
  refine right y wy ?_
  clear wy
  induction r with
  | refl => exact left x wx
  | @tail z w _ edge ih =>
    obtain ⟨t,hit⟩ := edge
    exact of_not_not fun nw => no ⟨z,w,t,hit,ih,nw⟩

theorem hidden (h : ∀ i, ContinuousOn (E i) (Icc a b)) (ab : a < b)
    (hi : Sole E i a) (hj : Sole E j b) (diff : i ≠ j)
    (ground : ℝ → ℝ) (loses : ∀ t ∈ Ioo a b, ∀ k, ground t < E k t) :
    ∃ k t, ExitAt E a b i k t ∧ i ≠ k ∧ ground t < E i t ∧ E i t = E k t := by
  obtain ⟨k,⟨t,hit⟩,_⟩ := (chain h ab hi hj).cases_head.resolve_left diff
  exact ⟨k,t,hit,hit.distinct,loses t hit.1 i,hit.equal⟩

/-- A label attaining the least endpoint energy. -/
def Floor (e : ι → ℝ) (i : ι) := ∀ j, e i ≤ e j

/-- The two endpoint energy tables force a tie for the minimum along
every continuous interpolation in the space of sector energies. -/
def Forced (e f : ι → ℝ) : Prop :=
  ∀ E : ι → ℝ → ℝ, (∀ i, ContinuousOn (E i) (Icc 0 1)) →
    (∀ i, E i 0 = e i) → (∀ i, E i 1 = f i) →
    ∃ i j t, t ∈ Ioo (0 : ℝ) 1 ∧ i ≠ j ∧ Wins E i t ∧ Wins E j t

omit [Finite ι] in
/-- Keep the endpoint energies exactly. Raise all competitors of a
shared minimizer by a strictly positive penalty on the open interval. -/
theorem avoid {e f : ι → ℝ} (he : Floor e i) (hf : Floor f i) :
    ∃ E : ι → ℝ → ℝ, (∀ l, ContinuousOn (E l) (Icc 0 1)) ∧
      (∀ l, E l 0 = e l) ∧ (∀ l, E l 1 = f l) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, Sole E i t := by
  classical
  let E := fun l t => (1-t)*e l + t*f l + if l = i then 0 else t*(1-t)
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro l
    have hc : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
    apply Continuous.continuousOn
    apply Continuous.add ((hc.mul continuous_const).add (continuous_id.mul continuous_const))
    by_cases eq : l = i
    · simp only [if_pos eq]
      exact continuous_const
    · simp only [if_neg eq]
      exact continuous_id.mul hc
  · intro l
    simp [E]
  · intro l
    simp [E]
  intro t ht
  have strict : ∀ l, l ≠ i → E i t < E l t := by
    intro l ne
    simp only [E,if_true,if_neg ne,add_zero]
    have u := sub_pos.mpr ht.2
    have v := add_le_add (mul_le_mul_of_nonneg_left (he l) u.le)
      (mul_le_mul_of_nonneg_left (hf l) ht.1.le)
    exact v.trans_lt (lt_add_of_pos_right _ (mul_pos ht.1 u))
  constructor
  · intro l
    rcases eq_or_ne l i with rfl|ne
    · exact le_rfl
    · exact (strict l ne).le
  intro l hl
  exact of_not_not fun ne => (strict l ne).not_ge (hl i)

/-- Sharp endpoint criterion for arbitrary continuous sector-energy paths.
The converse does not impose any prescribed microscopic coupling family. -/
theorem forced_iff [Nonempty ι] (e f : ι → ℝ) :
    Forced e f ↔ ¬ ∃ i, Floor e i ∧ Floor f i := by
  constructor
  · rintro force ⟨i,he,hf⟩
    obtain ⟨E,h,e0,e1,sole⟩ := avoid he hf
    obtain ⟨x,y,t,ht,ne,hx,hy⟩ := force E h e0 e1
    exact ne (((sole t ht).2 x hx).trans ((sole t ht).2 y hy).symm)
  intro sep E h e0 e1
  have left : ∀ i, Wins E i 0 ↔ Floor e i := by
    intro i
    simp only [Wins,Floor,e0]
  have right : ∀ i, Wins E i 1 → ¬ Floor e i := by
    intro i h1 he
    simp only [Wins,e1] at h1
    exact sep ⟨i,he,h1⟩
  obtain ⟨l,_,wl⟩ := Set.exists_min_image (univ : Set ι) e Set.finite_univ univ_nonempty
  obtain ⟨x,y,t,hit,_,_⟩ := cross_cut h zero_lt_one ((left l).mpr (fun j => wl j (mem_univ _)))
    (Floor e) (fun m => (left m).mp) right
  exact ⟨x,y,t,hit.1,hit.distinct,hit.2.1,hit.2.2.1⟩

assert_kernel_only chain_between_sets
assert_kernel_only cross_cut
assert_kernel_only avoid
assert_kernel_only forced_iff
assert_kernel_only ExitAt.ordered
assert_kernel_only chain
assert_kernel_only hidden

end TetraStereo.Combinatorics.SpinCrossing
