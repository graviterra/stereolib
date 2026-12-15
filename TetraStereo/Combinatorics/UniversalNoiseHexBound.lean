import TetraStereo.Combinatorics.UniversalNoiseHexGeneralBound

/-!
# The sharp separation of an ideal chair from a flexible hexagon

Write a, b, c for 11 minus three times each opposite squared distance.
For a nonchair the midpoints lie on a line and the half-diagonals span
a plane. The resulting two symmetric equations force some deficit to be
at least 4√6 − 8. At equality the other two deficits are fixed as well.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
noncomputable section

def k : ℝ := 4 * Real.sqrt 6 - 8

theorem k_sq : k^2 + 16*k = 32 := by
  unfold k
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]

theorem k_pos : 0 < k := by
  have t := Real.sqrt_nonneg 6
  have h : (2 : ℝ) < Real.sqrt 6 := by
    nlinarith only [t,Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  unfold k
  linarith only [h]

theorem k_lt : k < 2 := by
  linarith only [k_sq, sq_pos_of_pos k_pos]

variable {a b c : ℝ}

theorem k_general : 3 * General.k (8/3) = k := by
  have lo : (1:ℝ) < 8/3 := by norm_num
  have hi : (8:ℝ)/3 < 3 := by norm_num
  have e : (3*General.k (8/3) - k)*(3*General.k (8/3) + k + 16) = 0 := by
    linarith only [General.k_sq lo hi, k_sq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (show 0 < 3*General.k (8/3) + k + 16 by linarith only [General.k_pos lo hi, k_pos]).ne')

theorem equality (ab : 0 ≤ a+b) (bc : 0 ≤ b+c) (ca : 0 ≤ c+a)
    (line : a*b+b*c+c*a=0)
    (det : 256-96*(a+b+c)+11*(a*b+b*c+c*a)-a*b*c=0)
    (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) :
    (a = -k/2 ∧ b = k ∧ c = k) ∨ (a = k ∧ b = -k/2 ∧ c = k) ∨
    (a = k ∧ b = k ∧ c = -k/2) := by
  have ha' : a/3 ≤ General.k (8/3) := by linarith only [ha,k_general]
  have hb' : b/3 ≤ General.k (8/3) := by linarith only [hb,k_general]
  have hc' : c/3 ≤ General.k (8/3) := by linarith only [hc,k_general]
  rcases General.equality (by norm_num) (by norm_num) (by linarith only [ab])
    (by linarith only [bc]) (by linarith only [ca]) (by linarith only [line])
    (by linarith only [det,line]) ha' hb' hc' with e|e|e
  · left
    refine ⟨?_,?_,?_⟩ <;> linarith only [e.1,e.2.1,e.2.2,k_general]
  · right; left
    refine ⟨?_,?_,?_⟩ <;> linarith only [e.1,e.2.1,e.2.2,k_general]
  right; right
  refine ⟨?_,?_,?_⟩ <;> linarith only [e.1,e.2.1,e.2.2,k_general]

theorem lower (ab : 0 ≤ a+b) (bc : 0 ≤ b+c) (ca : 0 ≤ c+a)
    (line : a*b+b*c+c*a=0)
    (det : 256-96*(a+b+c)+11*(a*b+b*c+c*a)-a*b*c=0) :
    k ≤ a ∨ k ≤ b ∨ k ≤ c := by
  by_contra! h
  rcases equality ab bc ca line det h.1.le h.2.1.le h.2.2.le with e|e|e
  · exact h.2.1.ne e.2.1
  · exact h.1.ne e.1
  exact h.1.ne e.1

assert_kernel_only k_sq
assert_kernel_only k_pos
assert_kernel_only k_lt
assert_kernel_only k_general
assert_kernel_only equality
assert_kernel_only lower
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
