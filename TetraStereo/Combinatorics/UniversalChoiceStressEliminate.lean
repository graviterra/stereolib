import TetraStereo.Combinatorics.UniversalChoiceStressRows
import TetraStereo.Combinatorics.UniversalChoiceStressSchur

/-! # Recovering a pivot exclusively from other sites

A general checked row may be zero. A successful positive Schur
pivot has coefficient one on its site. Isolating this coefficient
gives an affine combination with the pivot absent from the sum.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Stress

variable {I E J : Type} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : I → I → ℚ} {xs : List I} {i : I}

theorem unit_pivot (h : success m xs) (hi : i ∈ xs) :
    ∃ j, rows (pivots m xs) j i = 1 := by
  induction xs generalizing m with
  | nil => contradiction
  | cons k ks ih =>
    rw [success] at h
    rw [pivots]
    rcases List.mem_cons.mp hi with rfl | rest
    · exact ⟨⟨0,Nat.zero_lt_succ _⟩,div_self h.1.ne'⟩
    obtain ⟨j,hj⟩ := ih h.2 rest
    exact ⟨j.succ,hj⟩

variable [Fintype I] [DecidableEq I] [Fintype E] [Fintype J]
  {w : E → ℚ} {edges : E → I × I} {d : J → ℚ} {u : J → I → ℚ} {p : I → V}

theorem eliminate_site (check' : check w edges d u = true) (z : total w edges p ≤ 0)
    (j : J) (one : u j i = 1) :
    (∑ k ∈ Finset.univ.erase i, -u j k) = 1 ∧
    p i = ∑ k ∈ Finset.univ.erase i, (-(u j k:ℝ)) • p k := by
  have a := affine check' j
  have b := forced check' z j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),one] at a
  rw [read,← Finset.add_sum_erase _ _ (Finset.mem_univ i),one,Rat.cast_one,one_smul] at b
  rw [Finset.sum_neg_distrib]
  simp only [neg_smul,Finset.sum_neg_distrib]
  exact ⟨by linarith only [a],eq_neg_of_add_eq_zero_left b⟩

theorem positive_elimination (h : success (laplacian w edges) xs)
    (z : total w edges p ≤ 0) (hi : i ∈ xs) :
    ∃ r : I → ℚ, (∑ k ∈ Finset.univ.erase i, r k) = 1 ∧
      p i = ∑ k ∈ Finset.univ.erase i, (r k:ℝ) • p k := by
  obtain ⟨j,one⟩ := unit_pivot h hi
  obtain ⟨sum,eq⟩ := eliminate_site (check_pivots h) z j one
  exact ⟨fun k => -rows _ j k,sum,by simpa only [Rat.cast_neg] using eq⟩

assert_kernel_only unit_pivot
assert_kernel_only eliminate_site
assert_kernel_only positive_elimination
end TetraStereo.Combinatorics.Universal.Choice.Stress
