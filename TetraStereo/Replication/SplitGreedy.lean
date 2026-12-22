import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A loss bound from disjoint short tests

The center has gains p and costs X on the second row. The n positions
of the second row have gains r and costs y on the center. If that row
wins and n ≤ q, its total cost Y on the center must be at least one nth
of the gain on any q*n center positions. This applies to several
neighbors at once, even if each neighbor has a different gain profile.
-/
noncomputable section
namespace Replication.GraphMargin.Greedy
open Finset
variable {I J : Type*} {A : Finset I} {B : Finset J}
  {p X : I → ℝ} {r y : J → ℝ} {q n : ℕ} {Y : ℝ}

/-- Some group of size at most q beats t, by partition into n groups. -/
private lemma group {t : ℝ} (ht : 0 ≤ t) (size : A.card ≤ q*n)
    (large : n*t < ∑ i ∈ A, p i) :
    ∃ U ⊆ A, U.card ≤ q ∧ t < ∑ i ∈ U, p i := by
  classical
  induction n generalizing A with
  | zero =>
    have e : A = ∅ := card_eq_zero.mp (by simpa using size)
    simp [e] at large
  | succ n ih =>
    rw [Nat.mul_succ] at size
    push_cast at large
    by_cases small : A.card ≤ q
    · exact ⟨A,Subset.rfl,small,by nlinarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg _]⟩
    obtain ⟨U,hU,cU⟩ := exists_subset_card_eq (le_of_not_ge small)
    by_cases good : t < ∑ i ∈ U, p i
    · exact ⟨U,hU,cU.le,good⟩
    obtain ⟨V,hV,v⟩ := ih (A := A \ U) (by rw [card_sdiff_of_subset hU]; omega)
      (by linarith [sum_sdiff (f := p) hU])
    exact ⟨V,hV.trans sdiff_subset,v⟩

/-- Minimal groups have bounded overshoot. A singleton costs at most Y,
and a larger group costs at most twice the threshold. -/
private lemma take_group {t : ℝ} (ht : 0 ≤ t) (size : A.card ≤ q*n)
    (large : n*t < ∑ i ∈ A, p i) (cap : ∀ i ∈ A, p i ≤ Y) :
    ∃ U ⊆ A, U.card ≤ q ∧ t < ∑ i ∈ U, p i ∧
      ((∑ i ∈ U, p i) ≤ Y ∨ (∑ i ∈ U, p i) ≤ 2*t) := by
  classical
  let F := A.powerset.filter (fun S => S.card ≤ q ∧ t < ∑ i ∈ S, p i)
  obtain ⟨V,hV,v⟩ := group ht size large
  obtain ⟨U,hU,hmin⟩ := exists_min_image F card
    ⟨V,mem_filter.mpr ⟨mem_powerset.mpr hV,v⟩⟩
  obtain ⟨sub,cs,lt⟩ := mem_filter.mp hU
  have s := mem_powerset.mp sub
  refine ⟨U,s,cs,lt,?_⟩
  by_cases hi : ∃ i ∈ U, t < p i
  · obtain ⟨i,hi,gt⟩ := hi
    have le := hmin {i} (mem_filter.mpr
      ⟨mem_powerset.mpr (singleton_subset_iff.mpr (s hi)),
      (card_le_card (singleton_subset_iff.mpr hi)).trans cs,by simpa⟩)
    have e := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) le
    exact Or.inl (by rw [← e,sum_singleton]; exact cap i (s hi))
  push Not at hi
  have ne : U.Nonempty := by
    by_contra! e
    rw [e,sum_empty] at lt
    exact ht.not_gt lt
  obtain ⟨i,h⟩ := ne
  have stop : ∑ k ∈ U.erase i, p k ≤ t := by
    by_contra! big
    exact (card_erase_lt_of_mem h).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans s),
        (card_le_card (erase_subset _ _)).trans cs,big⟩))
  exact Or.inr (by linarith [hi i h,add_sum_erase U p h])

/-- Charge one disjoint group to each remaining position. For every
remaining j, the strict reserve is at least n times y j. Removing a
largest y maintains the reserve even if its group overshoots Y. -/
private lemma pack (size : A.card ≤ q*n)
    (cap : ∀ i ∈ A, p i ≤ Y) (nn : ∀ i ∈ A, 0 ≤ X i)
    (yn : ∀ j ∈ B, 0 ≤ y j) (budget : ∑ j ∈ B, y j ≤ Y)
    (reserve : ∀ j ∈ B, ((B.card:ℝ)-1)*Y + (∑ k ∈ B, y k) +
      ((n:ℝ)-B.card)*y j < ∑ i ∈ A, p i)
    (block : ∀ U ⊆ A, U.card ≤ q → ∀ j ∈ B, y j < ∑ i ∈ U, p i → r j ≤ ∑ i ∈ U, X i) :
    ∑ j ∈ B, r j ≤ ∑ i ∈ A, X i := by
  classical
  induction B using Finset.strongInductionOn generalizing A with
  | _ B ih =>
    by_cases empty : B = ∅
    · rw [empty,sum_empty]
      exact sum_nonneg nn
    obtain ⟨j,hj,best⟩ := exists_max_image B y (nonempty_iff_ne_empty.mpr empty)
    have jy := single_le_sum yn hj
    have large : n * y j < ∑ i ∈ A, p i := by
      have one : (1:ℝ) ≤ B.card := by exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨j,hj⟩)
      linarith [reserve j hj,mul_nonneg (sub_nonneg.mpr one)
        (sub_nonneg.mpr (jy.trans budget))]
    obtain ⟨U,s,c,gt,over⟩ := take_group (yn j hj) size large cap
    have sub := erase_subset j B
    have b := sum_le_sum_of_subset_of_nonneg sub (f := y) (fun k hk _ => yn k hk)
    have res (k) (hk : k ∈ B.erase j) :
        (((B.erase j).card:ℝ)-1)*Y + (∑ l ∈ B.erase j, y l) +
        ((n:ℝ)-(B.erase j).card)*y k < ∑ i ∈ A \ U, p i := by
      have pay : ∑ i ∈ U, p i ≤ Y + y j - y k := by
        have pair : y j + y k ≤ Y := by
          linarith [single_le_sum (f := y) (fun l hl => yn l (sub hl)) hk,
            add_sum_erase B y hj]
        rcases over with h | h <;> linarith [best k (sub hk)]
      have card : (B.card:ℝ) = (B.erase j).card + (1:ℝ) := by
        exact_mod_cast (card_erase_add_one hj).symm
      linarith [reserve k (sub hk),add_sum_erase B y hj,
        sum_sdiff (f := p) s,congrArg (· * Y) card,congrArg (· * y k) card]
    have tail := ih (B.erase j) (erase_ssubset hj) (A := A \ U)
      ((card_le_card sdiff_subset).trans size)
      (fun i h => cap i (sdiff_subset h)) (fun i h => nn i (sdiff_subset h))
      (fun k h => yn k (sub h)) (b.trans budget) res
      (fun V hV d k hk => block V (hV.trans sdiff_subset) d k (sub hk))
    linarith [block U s c j hj gt,add_sum_erase B r hj,sum_sdiff (f := X) s]

/-- The bound with an explicit cap, also useful for larger second rows. -/
theorem capped (size : A.card ≤ q*B.card)
    (cap : ∀ i ∈ A, p i ≤ ∑ j ∈ B, y j)
    (nn : ∀ i ∈ A, 0 ≤ X i) (yn : ∀ j ∈ B, 0 ≤ y j)
    (win : ∑ i ∈ A, X i < ∑ j ∈ B, r j)
    (block : ∀ U ⊆ A, U.card ≤ q → ∀ j ∈ B, y j < ∑ i ∈ U, p i → r j ≤ ∑ i ∈ U, X i) :
    ∑ i ∈ A, p i ≤ B.card * ∑ j ∈ B, y j := by
  by_contra! big
  exact win.not_ge (pack size cap nn yn le_rfl (fun _ _ => by linarith) block)

/-- A pair test on at most q+1 positions supplies the cap automatically
when the second row owns at most q positions. -/
theorem bound (size : A.card ≤ q*B.card) (few : B.card ≤ q)
    (nn : ∀ i ∈ A, 0 ≤ X i) (yn : ∀ j ∈ B, 0 ≤ y j)
    (win : ∑ i ∈ A, X i < ∑ j ∈ B, r j)
    (block : ∀ U ⊆ A, ∀ V ⊆ B, U.card + V.card ≤ q+1 →
      (∑ i ∈ U, p i) ≤ (∑ j ∈ V, y j) ∨ (∑ j ∈ V, r j) ≤ ∑ i ∈ U, X i) :
    ∑ i ∈ A, p i ≤ B.card * ∑ j ∈ B, y j := by
  apply capped size _ nn yn win
  · intro U s c j hj gt
    have h := block U s {j} (singleton_subset_iff.mpr hj) (by simp; omega)
    simp only [sum_singleton] at h
    exact h.resolve_left gt.not_ge
  intro i hi
  have h := block {i} (singleton_subset_iff.mpr hi) B Subset.rfl (by simp; omega)
  simp only [sum_singleton] at h
  exact h.resolve_right ((single_le_sum nn hi).trans_lt win).not_ge

#print axioms capped
#print axioms bound
end Replication.GraphMargin.Greedy
