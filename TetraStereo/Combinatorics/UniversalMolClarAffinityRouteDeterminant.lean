import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteFlat

/-! # A determinant test for the last two axes -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section

theorem residual {a b c d k l m n u v z w : ℝ}
    (h : nontrivial u v) (g : nontrivial z w)
    (f : a*u+b*v=0) (t : c*z+d*w=0)
    (p : k*u*z+l*u*w+m*v*z+n*v*w=0) :
    k*b*d - l*b*c - m*a*d + n*a*c = 0 := by
  obtain ⟨r,ru,rv⟩ := perpendicular h f
  obtain ⟨s,sz,sw⟩ := perpendicular g t
  rw [←rv,←sw,show b = -(r*u) by linarith only [ru],show d = -(s*z) by linarith only [sz]]
  linear_combination r*s*p

theorem impossible_linear {a b c x : ℝ}
    (h : a*x^2=1) (u : b+c*x=0) (d : a*b^2 ≠ c^2) : False := by
  apply d
  rw [show b = -(c*x) by linarith only [u],neg_sq,mul_pow,mul_left_comm,h,mul_one]

theorem no_zero {a x : ℝ} (h : a*x^2 = 1) : x ≠ 0 := by
  intro e
  simp [e] at h

assert_kernel_only residual
assert_kernel_only impossible_linear

end
end TetraStereo.Clar.Affinity.Route
