import TetraStereo.Combinatorics.FourLawSZShiftRaw

/-! A denominator-free proof of the degree-six nonsquare obstruction from
two mixed midpoint identities at eight and ten. -/
namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Rank-one elimination of two unknown fifth moments. -/
theorem triangle_square {F : Type*} [Field F] {x y u v h k l d : F}
    (two : (2:F) ≠ 0) (diff : x^2 ≠ y^2)
    (six : h*d = 6*(x^2-y^2)) (eight : k*d = 2*(x*u-y*v))
    (ten : l*d = u^2-v^2) :
    (h*u-3*k*x)^2 = (9*k^2-6*h*l)*y^2 := by
  let M := h*u-3*k*x
  let N := h*v-3*k*y
  have e : x*M = y*N := by
    apply mul_left_cancel₀ two
    unfold M N
    linear_combination k * six - h * eight
  have f : M^2-N^2 = (6*h*l-9*k^2)*(x^2-y^2) := by
    unfold M N
    linear_combination -h^2 * ten + 3*h*k * eight + (h*l-3*k^2) * six
  change M^2 = _
  apply mul_left_cancel₀ (sub_ne_zero.mpr diff)
  linear_combination (x*M+y*N)*e - y^2 * f

assert_kernel_only triangle_square
end
end TetraStereo.Four.Midpoint
