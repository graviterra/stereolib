import TetraStereo.Combinatorics.UniversalMolClarPlaneFrame

/-! # Two projective axes and real projective cross-ratios -/
namespace TetraStereo.Clar.Plane
open Product
open scoped ComplexConjugate Classical
noncomputable section
variable {A B : Axis}

def cross (A : Axis) (r : Bra) := conj (y A r) * x A r

theorem aligned (h : Ortho A) (g : Ortho B) :
    cross A (B false) * conj (cross A (B true)) =
      cross A (B true) * conj (cross A (B false)) := by
  have f (i j : Bool) (n : i ≠ j) : conj (x A (B i)) * x A (B j) =
      -(conj (y A (B i)) * y A (B j)) :=
    eq_neg_of_add_eq_zero_left (by rw [h.in_frame,g i j,if_neg n,mul_zero])
  simp only [cross,map_mul,starRingEnd_self_apply]
  calc
    _ = (conj (y A (B false)) * y A (B true)) *
          (conj (x A (B true)) * x A (B false)) := by ring
    _ = (conj (y A (B true)) * y A (B false)) *
          (conj (x A (B false)) * x A (B true)) := by
      rw [f _ _ (by decide),f false true (by decide)]
      ring
    _ = _ := by ring

theorem shared (p q : ℂ) (h : p * conj q = q * conj p) :
    ∃ k : ℂ, k ≠ 0 ∧ p = k * conj p ∧ q = k * conj q := by
  by_cases m : p = 0
  · by_cases n : q = 0
    · exact ⟨1,by simp [m,n]⟩
    exact ⟨q / conj q,by simp [n],by simp [m],(div_mul_cancel₀ q (by simp [n])).symm⟩
  have ne : conj p ≠ 0 := by simp [m]
  refine ⟨p / conj p,div_ne_zero m ne,(div_mul_cancel₀ p ne).symm,?_⟩
  rw [div_mul_eq_mul_div,h,mul_div_cancel_right₀ _ ne]

def Uses (A B : Axis) (r : Bra) := ∃ i, r = A i ∨ r = B i

theorem two (h : Ortho A) (g : Ortho B) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ r, Uses A B r → cross A r = k * conj (cross A r) := by
  obtain ⟨k,nk,p,q⟩ := shared _ _ (aligned h g)
  refine ⟨k,nk,?_⟩
  rintro r ⟨i,eq|eq⟩
  · have e : cross A (A i) = 0 := by cases i <;> simp [cross,x,y,wedge,mul_comm]
    simp [eq,e]
  subst r
  cases i
  · exact p
  exact q

theorem local_phase {a b k : ℂ} (nk : k ≠ 0) (h : conj b * a = k * conj (conj b * a)) :
    ∃ s : ℂ, conj a = s * a ∧ conj b = k * s * b := by
  by_cases n : a = 0
  · by_cases m : b = 0
    · exact ⟨1,by simp [n,m]⟩
    refine ⟨conj b / (k*b),by simp [n],?_⟩
    rw [mul_comm k,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero nk m)]
  refine ⟨conj a / a,(div_mul_cancel₀ _ n).symm,?_⟩
  apply mul_right_cancel₀ n
  rw [h,map_mul,starRingEnd_self_apply,mul_assoc k,mul_assoc k,mul_right_comm _ b a,
    div_mul_cancel₀ _ n,mul_comm b]

assert_kernel_only two
assert_kernel_only local_phase
end
end TetraStereo.Clar.Plane
