import TetraStereo.Replication.SplitGreedy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Adding greedy loss bounds over a weighted star

Write Q for the sum of the selected incident edge weights. If each
neighbor has n positions on an edge of weight q with n ≤ q and q*n ≤ Q,
the center must have at least Q+1 positions. Neighbors need not be
independent and the positive scores of any one row can all differ.
-/
noncomputable section
namespace Replication.GraphMargin.Greedy
open Finset

private theorem average {W : Type*} {A : Finset W} {p : W → ℝ} {k N : ℕ} {D : ℝ}
    (cap : k ≤ N) (size : A.card ≤ N) (nn : 0 ≤ D)
    (all : ∀ U ⊆ A, U.card ≤ k → ∑ i ∈ U, p i ≤ D) :
    k * (∑ i ∈ A, p i) ≤ N * D := by
  classical
  induction A using Finset.strongInductionOn generalizing N with
  | _ A ih =>
    rcases le_or_gt A.card k with small | large
    · exact (mul_le_mul_of_nonneg_left (all A Subset.rfl small) (Nat.cast_nonneg k)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) nn)
    obtain ⟨i,hi,lo⟩ := exists_min_image A p (card_pos.mp (by omega))
    obtain ⟨U,s,c⟩ := exists_subset_card_eq large.le
    have item : k * p i ≤ D := by
      have u := sum_le_sum (s := U) (f := fun _ => p i) (fun w h => lo w (s h))
      simpa [c] using u.trans (all U s c.le)
    have rem := ih (A.erase i) (erase_ssubset hi) (N := N-1) (by omega)
      (by rw [card_erase_of_mem hi]; omega)
      (fun V hV => all V (hV.trans (erase_subset _ _)))
    rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] at rem
    rw [← add_sum_erase A p hi]
    linarith

/-- Rescale the loss bound to any common count N covering both sizes. -/
theorem scaled {I J : Type*} {A : Finset I} {B : Finset J}
    {p X : I → ℝ} {r y : J → ℝ} {q N : ℕ}
    (size : A.card ≤ N) (room : q*B.card ≤ N) (few : B.card ≤ q)
    (nn : ∀ i ∈ A, 0 ≤ X i) (yn : ∀ j ∈ B, 0 ≤ y j)
    (win : ∑ i ∈ A, X i < ∑ j ∈ B, r j)
    (block : ∀ U ⊆ A, ∀ V ⊆ B, U.card + V.card ≤ q+1 →
      (∑ i ∈ U, p i) ≤ (∑ j ∈ V, y j) ∨ (∑ j ∈ V, r j) ≤ ∑ i ∈ U, X i) :
    q * (∑ i ∈ A, p i) ≤ N * ∑ j ∈ B, y j := by
  have ne : B.Nonempty := by
    by_contra! z
    rw [z,sum_empty] at win
    exact (sum_nonneg nn).not_gt win
  have small (U) (s : U ⊆ A) (h : U.card ≤ q*B.card) :
      ∑ i ∈ U, p i ≤ B.card * ∑ j ∈ B, y j :=
    bound h few (fun i hi => nn i (s hi)) yn
      ((sum_le_sum_of_subset_of_nonneg s (fun i hi _ => nn i hi)).trans_lt win)
      (fun V hv => block V (hv.trans s))
  have a := average room size (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg yn)) small
  rw [Nat.cast_mul] at a
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < B.card by exact_mod_cast card_pos.mpr ne)
  linarith

variable {I W : Type*} [Fintype W] (g : I → W → ℝ)

private def owned (i : I) := univ.filter fun w => 0 < g i w

private lemma net (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k)
    (win : ∀ i, 0 < ∑ w, g i w) (i : I) (S : Finset I) (outside : i ∉ S) :
    ∑ j ∈ S, ∑ w ∈ owned g j, -g i w < ∑ w ∈ owned g i, g i w := by
  classical
  simp only [owned,sum_filter]
  rw [sum_comm,← sub_pos,← sum_sub_distrib]
  refine (win i).trans_le (sum_le_sum fun w _ => ?_)
  by_cases hi : 0 < g i w
  · have neg (j) (hj : j ∈ S) : ¬ 0 < g j w :=
      fun h => outside ((single j i w h hi) ▸ hj)
    rw [if_pos hi,sum_eq_zero (fun j hj => if_neg (neg j hj)),sub_zero]
  rw [if_neg hi]
  by_cases ex : ∃ j ∈ S, 0 < g j w
  · obtain ⟨j,hj,h⟩ := ex
    rw [sum_eq_single_of_mem j hj,if_pos h]
    · linarith
    intro k _ ne
    exact if_neg (fun pos => ne (single k j w pos h))
  push Not at ex
  rw [sum_eq_zero (fun j hj => if_neg (not_lt.mpr (ex j hj))),sub_zero]
  exact le_of_not_gt hi

/-- Apply this to the positions of any winning word. In particular
two neighbors with two positions and weight two force five at the center. -/
theorem star (q : I → I → ℕ) (i : I) (S : Finset I) (outside : i ∉ S)
    (single : ∀ a b w, 0 < g a w → 0 < g b w → a = b)
    (win : ∀ a, 0 < ∑ w, g a w)
    (block : ∀ j ∈ S, ∀ s : Finset W, s.card ≤ q i j + 1 →
      (∑ w ∈ s, g i w) ≤ 0 ∨ (∑ w ∈ s, g j w) ≤ 0)
    (few : ∀ j ∈ S, (univ.filter fun w => 0 < g j w).card ≤ q i j)
    (room : ∀ j ∈ S, q i j * (univ.filter fun w => 0 < g j w).card ≤ ∑ k ∈ S, q i k) :
    1 + (∑ j ∈ S, q i j) ≤ (univ.filter fun w => 0 < g i w).card := by
  classical
  let Q := ∑ j ∈ S, q i j
  by_contra! small
  have size : (owned g i).card ≤ Q := by unfold owned Q; omega
  have pay (j) (hj : j ∈ S) :
      q i j * (∑ w ∈ owned g i, g i w) ≤ (Q:ℝ) * ∑ w ∈ owned g j, -g i w := by
    have ne : i ≠ j := fun e => outside (e.symm ▸ hj)
    have more : ∑ w ∈ owned g i, -g j w < ∑ w ∈ owned g j, g j w := by
      simpa using net g single win j {i} (by simpa using ne.symm)
    apply scaled size (room j hj) (few j hj) _ _ more
    · intro U hu V hv c
      have dis : Disjoint U V := disjoint_left.mpr (fun w x y =>
        ne (single i j w (mem_filter.mp (hu x)).2 (mem_filter.mp (hv y)).2))
      have h := block j hj (U ∪ V) ((card_union_le U V).trans c)
      rw [sum_union dis,sum_union dis] at h
      rw [sum_neg_distrib,sum_neg_distrib]
      rcases h with a | a
      · left; linarith
      · right; linarith
    · exact fun w hw => neg_nonneg.mpr (le_of_not_gt fun a =>
        ne (single i j w (mem_filter.mp hw).2 a))
    · exact fun w hw => neg_nonneg.mpr (le_of_not_gt fun a =>
        ne (single i j w a (mem_filter.mp hw).2))
  have full := net g single win i S outside
  have pos : 0 < (owned g i).card := card_pos.mpr (by
    by_contra! e
    have bad := net g single win i ∅ (notMem_empty i)
    simp [e] at bad)
  have qp : (0:ℝ) < Q := by exact_mod_cast pos.trans_le size
  have total := sum_le_sum pay
  rw [← sum_mul,← mul_sum,← Nat.cast_sum] at total
  exact (mul_lt_mul_of_pos_left full qp).not_ge total

#print axioms scaled
#print axioms star
end Replication.GraphMargin.Greedy
