import TetraStereo.Combinatorics.UniversalGuardJoint

/-! # Terminating measurements at an exceptional ring length -/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge

def FiniteAt (b : ℕ) (r : ℝ) := ∃ i a : ℕ, r * (b:ℝ)^i = a

variable {b : ℕ} {x y : ℝ}

theorem FiniteAt.mul (hx : FiniteAt b x) (hy : FiniteAt b y) : FiniteAt b (x*y) := by
  obtain ⟨i,a,u⟩ := hx
  obtain ⟨j,c,v⟩ := hy
  exact ⟨i+j,a*c,by rw [pow_add,mul_mul_mul_comm,u,v,Nat.cast_mul]⟩

theorem FiniteAt.add (hx : FiniteAt b x) (hy : FiniteAt b y) : FiniteAt b (x+y) := by
  obtain ⟨i,a,u⟩ := hx
  obtain ⟨j,c,v⟩ := hy
  refine ⟨i+j,a*b^j+c*b^i,?_⟩
  push_cast
  rw [pow_add,← u,← v]
  ring

theorem FiniteAt.sub (hx : FiniteAt b x) (hy : FiniteAt b y) (h : y ≤ x) :
    FiniteAt b (x-y) := by
  obtain ⟨i,a,u⟩ := hx
  obtain ⟨j,c,v⟩ := hy
  have q : c*b^i ≤ a*b^j := by
    have e : ((c*b^i:ℕ):ℝ) ≤ ((a*b^j:ℕ):ℝ) := by
      push_cast
      rw [← u,← v,mul_right_comm y]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
        (by positivity)
    exact_mod_cast e
  refine ⟨i+j,a*b^j-c*b^i,?_⟩
  rw [Nat.cast_sub q,pow_add]
  push_cast
  rw [← u,← v]
  ring

theorem reciprocal {r t : ℝ} (pos : 0 < r) (hr : FiniteAt b r) (ht : FiniteAt b t)
    (e : r^2+2*t*r = 1) : FiniteAt b r⁻¹ := by
  have eq : r⁻¹ = r+(t+t) := by
    apply mul_right_cancel₀ pos.ne'
    rw [inv_mul_cancel₀ pos.ne']
    linarith
  rw [eq]
  exact hr.add (ht.add ht)

theorem decimal_critical {r : ℝ} (l : 0 < r) (h : r ≤ 1)
    (hr : FiniteAt 10 r) (hi : FiniteAt 10 r⁻¹) : FiniteAt 10 (critical r) := by
  have g : r ≤ r⁻¹ := by rw [← one_div,le_div_iff₀ l]; nlinarith
  have e : critical r = (r⁻¹-r)*(1/2) := by unfold critical; field_simp
  rw [e]
  exact (hi.sub hr g).mul ⟨1,5,by norm_num⟩

assert_kernel_only FiniteAt.mul
assert_kernel_only reciprocal
assert_kernel_only decimal_critical
end TetraStereo.Combinatorics.Universal.Guard.Bridge
