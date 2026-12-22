import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A weighted activation step on a pair of rows

As long as each row wins on the remaining positions, choose a subset
of size one above the edge weight. The opposite scores of that subset
pay for any prescribed sets of the respective sizes on the two rows.
-/
noncomputable section
namespace Replication.GraphMargin.Activation
open Finset

variable {W : Type*} [DecidableEq W]
variable {I J U V : Finset W} {x y : W → ℝ}

/-- The losses on V cover every choice of at most k gains on I. -/
def Pays (I : Finset W) (x : W → ℝ) (k : ℕ) (V : Finset W) : Prop :=
  ∀ S ⊆ I, S.card ≤ k → (∑ i ∈ S, x i) + (∑ i ∈ V, x i) ≤ 0

private def Top (I : Finset W) (x : W → ℝ) (U : Finset W) : Prop :=
  U ⊆ I ∧ ∀ S ⊆ I, S.card = U.card → (∑ i ∈ S, x i) ≤ ∑ i ∈ U, x i

private theorem Top.more (h : Top I x U) (hne : U ≠ I) :
    ∃ i ∈ I, i ∉ U ∧ Top I x (insert i U) := by
  have he : (I \ U).Nonempty := sdiff_nonempty.mpr (fun s => hne (Subset.antisymm h.1 s))
  obtain ⟨i,hi,m⟩ := exists_max_image _ x he
  obtain ⟨ii,iu⟩ := mem_sdiff.mp hi
  refine ⟨i,ii,iu,insert_subset ii h.1,?_⟩
  intro S hS hc
  rw [card_insert_of_notMem iu] at hc
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card (show U.card < S.card by omega)
  have cn := card_erase_of_mem hj
  have a := h.2 (S.erase j) ((erase_subset _ _).trans hS) (by omega)
  rw [sum_insert iu, ← add_sum_erase S x hj]
  exact add_le_add (m j (mem_sdiff.mpr ⟨hS hj,hj'⟩)) a

private theorem top_one (I : Finset W) (x : W → ℝ) (h : I.Nonempty) :
    ∃ U, Top I x U ∧ U.card = 1 := by
  have z : Top I x ∅ := by
    refine ⟨empty_subset _,fun S _ h => ?_⟩
    rw [card_empty] at h
    rw [card_eq_zero.mp h]
  obtain ⟨i,_,_,hi⟩ := z.more h.ne_empty.symm
  exact ⟨_,hi,by simp⟩

private theorem grow (hx : 0 < (∑ i ∈ I, x i) + ∑ i ∈ J, x i)
    (hj : ∀ j ∈ J, x j ≤ 0) (ht : Top I x U) (hv : V ⊆ J)
    (paid : Pays I x (U.card-1) V) (hz : (∑ i ∈ U, x i) + ∑ i ∈ V, x i ≤ 0) :
    U ≠ I ∧ Pays I x U.card V := by
  constructor
  · rintro rfl
    have lo : (∑ i ∈ J \ V, x i) ≤ 0 := sum_nonpos fun i hi => hj i (mem_sdiff.mp hi).1
    linarith [sum_sdiff (f := x) hv]
  · intro S hs hc
    rcases hc.eq_or_lt with e|l
    · exact (add_le_add_left (ht.2 S hs e) _).trans hz
    · exact paid S hs (by omega)

private theorem extend {k : ℕ} (h : Pays I x k V) {i : W} (hi : i ∉ V)
    (neg : x i ≤ 0) : Pays I x k (insert i V) := by
  intro S hs hc
  rw [sum_insert hi]
  linarith [h S hs hc]

omit [DecidableEq W] in
private theorem start (h : ∀ j ∈ V, x j ≤ 0) : Pays I x 0 V := by
  intro S hs hc
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hc),sum_empty,zero_add]
  exact sum_nonpos h

/-- Spend q+1 positions to make q activations. The charges are on the
same side as the positions counted by a or b. -/
theorem pair_step (I J : Finset W) (x y : W → ℝ) (q : ℕ) (hq : 0 < q)
    (hi : ∀ i ∈ I, y i ≤ 0) (hj : ∀ j ∈ J, x j ≤ 0)
    (hx : 0 < (∑ i ∈ I, x i) + ∑ i ∈ J, x i)
    (hy : 0 < (∑ j ∈ J, y j) + ∑ j ∈ I, y j)
    (block : ∀ U ⊆ I, ∀ V ⊆ J, U.card + V.card ≤ q+1 →
      (∑ i ∈ U, x i) + (∑ i ∈ V, x i) ≤ 0 ∨ (∑ i ∈ V, y i) + (∑ i ∈ U, y i) ≤ 0) :
    ∃ U ⊆ I, ∃ V ⊆ J, ∃ a b : ℕ, a+b = q ∧
      U.card ≤ q ∧ V.card ≤ q ∧ U.card ≤ a+1 ∧ V.card ≤ b+1 ∧
      Pays I x a V ∧ Pays J y b U := by
  have fill (r : ℕ) (hr : r < q) :
      ∃ U V : Finset W, Top I x U ∧ Top J y V ∧ 0 < U.card ∧ 0 < V.card ∧
        U.card + V.card = r+2 ∧ Pays I x (U.card-1) V ∧ Pays J y (V.card-1) U := by
    induction r with
    | zero =>
      have neI : I.Nonempty := by
        by_contra! e
        rw [e,sum_empty,zero_add] at hx
        exact hx.not_ge (sum_nonpos hj)
      have neJ : J.Nonempty := by
        by_contra! e
        rw [e,sum_empty,zero_add] at hy
        exact hy.not_ge (sum_nonpos hi)
      obtain ⟨U,hu,cu⟩ := top_one I x neI
      obtain ⟨V,hv,cv⟩ := top_one J y neJ
      exact ⟨U,V,hu,hv,by omega,by omega,by omega,
        by rw [cu]; exact start (fun j h => hj j (hv.1 h)),
        by rw [cv]; exact start (fun i h => hi i (hu.1 h))⟩
    | succ r ih =>
      obtain ⟨U,V,hu,hv,cu,cv,huv,pu,pv⟩ := ih (by omega)
      rcases block U hu.1 V hv.1 (by omega) with h|h
      · obtain ⟨ne,paid⟩ := grow hx hj hu hv.1 pu h
        obtain ⟨i,hI,hU,ht⟩ := hu.more ne
        have c := card_insert_of_notMem hU
        exact ⟨_,V,ht,hv,by omega,cv,by omega,by simpa [c] using paid,extend pv hU (hi i hI)⟩
      · obtain ⟨ne,paid⟩ := grow hy hi hv hu.1 pv h
        obtain ⟨j,hJ,hV,ht⟩ := hv.more ne
        have c := card_insert_of_notMem hV
        exact ⟨U,_,hu,ht,cu,by omega,by omega,extend pu hV (hj j hJ),by simpa [c] using paid⟩
  obtain ⟨U,V,hu,hv,cu,cv,huv,pu,pv⟩ := fill (q-1) (by omega)
  rcases block U hu.1 V hv.1 (by omega) with h|h
  · exact ⟨U,hu.1,V,hv.1,U.card,V.card-1,by omega,by omega,by omega,by omega,by omega,
      (grow hx hj hu hv.1 pu h).2,pv⟩
  · exact ⟨U,hu.1,V,hv.1,U.card-1,V.card,by omega,by omega,by omega,by omega,by omega,
      pu,(grow hy hi hv hu.1 pv h).2⟩

#print axioms pair_step
end Replication.GraphMargin.Activation
