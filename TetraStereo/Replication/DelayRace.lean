import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Integer delay from a two-row selection argument

Choose a largest subset with both scores at most one and with at most
`m` positions from the first row and `n` from the second. A nonpositive
score forces the corresponding position limit to be attained, since one
more position of that row could otherwise be added. Deleting the subset
preserves the strict threshold for that row and costs at most one unit of
the other threshold. This gives a descent on the sum of thresholds.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

namespace DelayRace
variable {ι : Type*} [DecidableEq ι]
variable {I J S : Finset ι} {x y : ι → ℝ} {A B m n : ℕ}

private def Fits (I J : Finset ι) (x y : ι → ℝ) (m n : ℕ) (S : Finset ι) : Prop :=
  S ⊆ I ∪ J ∧ (I ∩ S).card ≤ m ∧ (J ∩ S).card ≤ n ∧
    (∑ i ∈ S, x i) ≤ 1 ∧ (∑ i ∈ S, y i) ≤ 1

private theorem Fits.swap (h : Fits I J x y m n S) : Fits J I y x n m S :=
  ⟨by rw [union_comm]; exact h.1, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

private theorem largest (I J : Finset ι) (x y : ι → ℝ) (m n : ℕ) :
    ∃ S, Fits I J x y m n S ∧ ∀ T, Fits I J x y m n T → T.card ≤ S.card := by
  classical
  let F := (I ∪ J).powerset.filter (Fits I J x y m n)
  have h : F.Nonempty := ⟨∅, by simp [F, Fits]⟩
  obtain ⟨S,hS,maxS⟩ := exists_max_image F card h
  exact ⟨S,(mem_filter.mp hS).2,fun T hT =>
    maxS T (mem_filter.mpr ⟨mem_powerset.mpr hT.1,hT⟩)⟩

private theorem leftover (hd : Disjoint I J) (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0)
    (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0) (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i)
    (hs : S ⊆ I ∪ J) (hz : (∑ i ∈ S, x i) ≤ 0) : A ≤ (I \ S).card := by
  have eq := sum_sdiff (f := x) hs
  rw [union_sdiff_distrib, sum_union (hd.mono sdiff_subset sdiff_subset)] at eq
  have lo : (∑ i ∈ J \ S, x i) ≤ 0 :=
    sum_nonpos fun i hi => (hj i (mem_sdiff.mp hi).1).2
  have up : (∑ i ∈ I \ S, x i) ≤ ((I \ S).card:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ I \ S, (1:ℝ) := sum_le_sum fun i h => (hi i (mem_sdiff.mp h).1).1
      _ = _ := by simp
  have lt : (A:ℝ) < ((I \ S).card:ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

private theorem saturated (hA : 0 < A) (hB : 0 < B) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hI : I.card < A + m*B)
    (hs : Fits I J x y m n S) (maxS : ∀ T, Fits I J x y m n T → T.card ≤ S.card)
    (hz : (∑ i ∈ S, x i) ≤ 0) :
    0 < B-1 ∧ (I \ S).card < A + m*(B-1) ∧ (I ∩ S).card = m := by
  obtain ⟨sub,ci,cj,_,sy⟩ := hs
  have low := leftover hd hi hj hx sub hz
  have full : (I ∩ S).card = m := by
    by_contra ne
    obtain ⟨i,hi'⟩ := card_pos.mp (hA.trans_le low)
    obtain ⟨hI',hS'⟩ := mem_sdiff.mp hi'
    have hJ' := disjoint_left.mp hd hI'
    obtain ⟨cap,neg⟩ := hi i hI'
    have add : Fits I J x y m n (insert i S) := by
      refine ⟨insert_subset (mem_union_left _ hI') sub, ?_, ?_, ?_, ?_⟩
      · rw [inter_insert_of_mem hI', card_insert_of_notMem (by simp [hS'])]
        omega
      · rwa [inter_insert_of_notMem hJ']
      · rw [sum_insert hS']
        exact (add_le_of_nonpos_right hz).trans cap
      · rw [sum_insert hS']
        exact (add_le_of_nonpos_left neg).trans sy
    have bad := maxS _ add
    rw [card_insert_of_notMem hS'] at bad
    omega
  have size := card_sdiff_add_card_inter I S
  have mul : m*B = m*(B-1) + m := by
    rw [← Nat.mul_succ, show (B-1).succ = B by omega]
  have shrink : (I \ S).card < A + m*(B-1) := by omega
  refine ⟨?_,shrink,full⟩
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e, mul_zero, add_zero] at shrink
  exact shrink.not_ge low

private theorem used (hs : S ⊆ I ∪ J) (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0)
    (hn : 0 < n) (sat : (∑ i ∈ S, y i) ≤ 0 → (J ∩ S).card = n) :
    (J \ S).card < J.card := by
  have size := card_sdiff_add_card_inter J S
  by_contra! e
  have z : (J ∩ S).card = 0 := by omega
  have low : (∑ i ∈ S, y i) ≤ 0 := by
    apply sum_nonpos
    intro i h
    rcases mem_union.mp (hs h) with h'|h'
    · exact (hi i h').2
    · exact ((card_pos.mpr ⟨i,mem_inter.mpr ⟨h',h⟩⟩).ne' z).elim
  exact hn.ne (z.symm.trans (sat low))

private theorem descent (fuel : ℕ) (h : A+B ≤ fuel) (hA : 0 < A) (hB : 0 < B)
    (hm : 0 < m) (hn : 0 < n) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hy : (B:ℝ)-1 < ∑ i ∈ I ∪ J, y i)
    (hI : I.card < A + m*B) (hJ : J.card < B + n*A)
    (block : ∀ S ⊆ I ∪ J, S.card ≤ m+n → (∑ i ∈ S, x i) ≤ 0 ∨ (∑ i ∈ S, y i) ≤ 0) :
    False := by
  induction fuel generalizing I J A B with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨S,hs,maxS⟩ := largest I J x y m n
    have satX := saturated hA hB hd hi hj hx hI hs maxS
    have satY := saturated hB hA hd.symm hj hi (by rwa [union_comm]) hJ hs.swap
      (fun T h => maxS T h.swap)
    obtain ⟨sub,ci,cj,sx,sy⟩ := hs
    have size : S.card ≤ m+n := by
      have eq : S = (I ∩ S) ∪ (J ∩ S) := by
        ext i
        simp only [mem_union,mem_inter]
        exact ⟨fun h => (mem_union.mp (sub h)).imp (fun a => ⟨a,h⟩) (fun a => ⟨a,h⟩),
          fun h => h.elim And.right And.right⟩
      exact (congrArg card eq).le.trans ((card_union_le _ _).trans (Nat.add_le_add ci cj))
    have eqX := sum_sdiff (f := x) sub
    have eqY := sum_sdiff (f := y) sub
    rw [union_sdiff_distrib] at eqX eqY
    have hd' : Disjoint (I \ S) (J \ S) := hd.mono sdiff_subset sdiff_subset
    have hi' : ∀ i ∈ I \ S, x i ≤ 1 ∧ y i ≤ 0 := fun i h => hi i (mem_sdiff.mp h).1
    have hj' : ∀ j ∈ J \ S, y j ≤ 1 ∧ x j ≤ 0 := fun j h => hj j (mem_sdiff.mp h).1
    have block' (T : Finset ι) (ht : T ⊆ (I \ S) ∪ (J \ S)) :=
      block T (ht.trans (union_subset_union sdiff_subset sdiff_subset))
    rcases block S sub size with hz|hz
    · obtain ⟨pos,shrink,_⟩ := satX hz
      have other := used sub hi hn (fun e => (satY e).2.2)
      refine ih (A := A) (B := B-1) (by omega) hA pos hd' hi' hj' ?_ ?_ shrink
        (by omega) block'
      · linarith
      · rw [Nat.cast_sub hB, Nat.cast_one]
        linarith
    · obtain ⟨pos,shrink,_⟩ := satY hz
      have other := used (I := J) (J := I) (S := S) (by rwa [union_comm]) hj hm
        (fun e => (satX e).2.2)
      refine ih (A := A-1) (B := B) (by omega) pos hB hd' hi' hj' ?_ ?_ (by omega)
        shrink block'
      · rw [Nat.cast_sub hA, Nat.cast_one]
        linarith
      · linarith

end DelayRace

/-- An integer obstruction for two disjoint sets of positions. The two
quotients use opposite thresholds and are rounded down separately. -/
theorem delay_race {ι : Type*} [DecidableEq ι] (I J : Finset ι) (x y : ι → ℝ)
    (A B q : ℕ) (hA : 0 < A) (hB : 0 < B) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hy : (B:ℝ)-1 < ∑ i ∈ I ∪ J, y i)
    (block : ∀ S ⊆ I ∪ J, S.card ≤ q+1 → (∑ i ∈ S, x i) ≤ 0 ∨ (∑ i ∈ S, y i) ≤ 0) :
    q ≤ (I.card-A)/B + (J.card-B)/A := by
  by_contra! bad
  let m := (I.card-A)/B + 1
  let n := (J.card-B)/A + 1
  have hI : I.card-A < m*B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
  have hJ : J.card-B < n*A := (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self _)
  exact DelayRace.descent (A+B) le_rfl hA hB (m := m) (n := n)
    (Nat.succ_pos _) (Nat.succ_pos _) hd hi hj hx hy (by omega) (by omega)
    (fun S hs h => block S hs (by unfold m n at h; omega))

#print axioms delay_race
end Replication.GraphMargin
