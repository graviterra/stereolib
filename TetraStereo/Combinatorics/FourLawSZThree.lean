import TetraStereo.Combinatorics.FourLawSZGram

/-! The order-three calculation, including the all-real equilateral row. -/
namespace TetraStereo.Four.Rotate
noncomputable section

/-- No divisions by differences of the slopes. This includes all coincidences. -/
theorem triangle_three {a b c S x y : ℝ} (nonzero : S ≠ 0) (cycle : a*b*c = 1)
    (first : S + a*(x-S) = -S + b*(x+S))
    (turn : y = S + a*(x-S))
    (second : S + b*(y-S) = -S + c*(y+S)) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  have h : 2*((c-1)*(a-b)-a*(b-1)*(b-c))*S = 0 := by
    linear_combination a*(b-c)*first - (a-b)*second + (a-b)*(b-c)*turn
  have f := (mul_eq_zero.mp h).resolve_right nonzero
  have g : (a*b-a)^2 + (a-1)^2 + (1-a*b)^2 = 0 := by
    linear_combination 2*(a-1)*cycle - a*f
  have ha : a = 1 := by nlinarith [sq_nonneg (a*b-a), sq_nonneg (1-a*b)]
  subst a
  have hb : b = 1 := by nlinarith
  subst b
  exact ⟨rfl,rfl,by simpa using cycle⟩

/-- With a common fixed value on the equilateral triangle, reading two other
triangles in the two available orders forces the slopes. -/
theorem fixed_three {a b c u v w S x y : ℝ}
    (nonzero : S ≠ 0) (cycle : a*b*c = 1)
    (fa : a*S+u=S) (fb : b*S+v=S) (fc : c*S+w=S)
    (turn : a*x+u=y) (first : b*x-v=y) (second : b*y+v=c*y-w) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  apply triangle_three (x := x) (y := y) nonzero cycle
  · linear_combination turn - first - fa - fb
  · linear_combination fa - turn
  · linear_combination second - fb - fc

/-- If the equilateral value agrees, the mixed entries alone suffice.
The common real part is nonzero. The imaginary part may vanish. -/
theorem mixed_three {a b c R I x y z : ℝ}
    (nr : R ≠ 0) (cycle : a*b*c = 1)
    (turn : R + I*y = a*(R+I*x))
    (first : R - I*y = b*(R-I*x))
    (second : R + I*z = b*(R+I*y))
    (other : R - I*z = c*(R-I*y)) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  apply triangle_three (S := -R) (x := I*x) (y := I*y) (neg_ne_zero.mpr nr) cycle
  · linear_combination -turn - first
  · linear_combination turn
  · linear_combination -second - other

theorem mixed_invariance {L M N R I x y z : ℝ}
    (hl : 0 < L) (hm : 0 < M) (hn : 0 < N) (nr : R ≠ 0)
    (h₁ : (R+I*x)/L = (R+I*y)/M) (h₂ : (R-I*x)/M = (R-I*y)/N)
    (h₃ : (R+I*y)/M = (R+I*z)/N) (h₄ : (R-I*y)/N = (R-I*z)/L) :
    L = M ∧ M = N := by
  have step {A B t u : ℝ} (ha : 0 < A) (hb : 0 < B)
      (e : t / A = u / B) : u = B / A * t := by
    have h := (div_eq_div_iff ha.ne' hb.ne').mp e
    field_simp
    linear_combination -h
  obtain ⟨a,b,_⟩ := mixed_three nr (by field_simp : (M/L)*(N/M)*(L/N) = 1)
    (step hl hm h₁) (step hm hn h₂) (step hm hn h₃) (step hn hl h₄)
  exact ⟨((div_eq_one_iff_eq hl.ne').mp a).symm, ((div_eq_one_iff_eq hm.ne').mp b).symm⟩

assert_kernel_only triangle_three
assert_kernel_only fixed_three
assert_kernel_only mixed_three
assert_kernel_only mixed_invariance
#print axioms mixed_invariance
end
end TetraStereo.Four.Rotate
