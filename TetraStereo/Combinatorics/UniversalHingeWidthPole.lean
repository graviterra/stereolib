import TetraStereo.Combinatorics.UniversalHingeWidthSign

/-! # A common pole for all opposite sites of a biclique

Subtract squared distance constraints at a pole and at a second
junction. Averaging the resulting inequalities against the two other
weights gives a projection bound which holds simultaneously for all
opposite sites, using the same pole and the same convex combination. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

theorem pole_gap (p : Fin 3 → V) (y : V) (l u c : ℝ) (hc : 0 ≤ c)
    (dist : ∀ j, ‖p j-y‖^2 ∈ Set.Icc l u) (sep : ∀ j k, j ≠ k → c ≤ ‖p j-p k‖)
    (i : Fin 3) (w : Fin 3 → ℝ) (pos : ∀ j, 0 ≤ w j) (sum : (∑ j, w j) = 1)
    (wi : w i = 0) :
    c^2-(u-l) ≤ 2 * ⟪y-p i,(∑ j, w j • p j)-p i⟫_ℝ := by
  have each (j : Fin 3) : w j * (c^2-(u-l)) ≤
      2 * ⟪y-p i,w j • (p j-p i)⟫_ℝ := by
    by_cases h : i=j
    · simp [← h,wi]
    have d := norm_sub_sq_real (y-p i) (p j-p i)
    rw [sub_sub_sub_cancel_right,norm_sub_rev y (p j),norm_sub_rev y (p i)] at d
    have gap : c^2-(u-l) ≤ 2 * ⟪y-p i,p j-p i⟫_ℝ := by
      linarith only [d,(dist j).2,(dist i).1,pow_le_pow_left₀ hc (sep j i (Ne.symm h)) 2]
    rw [real_inner_smul_right,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left gap (pos j)
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  rw [← Finset.sum_mul,sum,one_mul,← Finset.mul_sum,← inner_sum] at all
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum,one_smul] at all
  exact all

theorem triangle_pole (p : Fin 3 → V) (a : Fin 3 → ℝ) (zero : ∑ j, a j = 0) (ne : a ≠ 0) :
    ∃ (i : Fin 3) (m : ℝ) (w : Fin 3 → ℝ),
      m ≠ 0 ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ w i = 0 ∧
      (∑ j, |a j|) = 2*|m| ∧ (∀ j, a j = m*((if i=j then 1 else 0) - w j)) ∧
      (∑ j, a j • p j) = m • (p i - ∑ j, w j • p j) ∧
      ∀ (y : V) (l u c : ℝ), 0 ≤ c → (∀ j, ‖p j-y‖^2 ∈ Set.Icc l u) →
        (∀ j k, j ≠ k → c ≤ ‖p j-p k‖) → c^2-(u-l) ≤ 2 * ⟪y-p i,(∑ j, w j • p j)-p i⟫_ℝ := by
  obtain ⟨i,m,w,nz,pos,sum,wi,ab,eq⟩ := triangle_sign a zero ne
  refine ⟨i,m,w,nz,pos,sum,wi,ab,eq,?_,fun y l u c hc dist sep =>
    pole_gap p y l u c hc dist sep i w pos sum wi⟩
  simp_rw [eq,mul_smul,sub_smul]
  rw [← Finset.smul_sum,Finset.sum_sub_distrib]
  simp [ite_smul]

assert_kernel_only pole_gap
assert_kernel_only triangle_pole
end
end TetraStereo.Combinatorics.Universal.Hinge
