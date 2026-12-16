import TetraStereo.Combinatorics.UniversalMolIdealFiveCore
import TetraStereo.Combinatorics.UniversalMolIdealFrame

/-!
# The five-turn obstruction

Every unit quintuple summing to zero in three dimensions leaves
the open interval (-3/4,-1/4) in at least one consecutive dot product.
With the exact ideal dot products, even the sum itself must have norm
at least 29/210. These bounds apply before any steric constraints.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal
open HexagonStrip
open scoped InnerProductSpace

variable (a b c d e : V) (ha : UnitDir a) (hb : UnitDir b) (hc : UnitDir c)
  (hd : UnitDir d) (he : UnitDir e)
include ha hb hc hd he

theorem five_gap {k : ℝ}
    (ab : |⟪a,b⟫_ℝ + 1/2| ≤ k) (bc : |⟪b,c⟫_ℝ + 1/2| ≤ k)
    (cd : |⟪c,d⟫_ℝ + 1/2| ≤ k) (de : |⟪d,e⟫_ℝ + 1/2| ≤ k)
    (ea : |⟪e,a⟫_ℝ + 1/2| ≤ k) (sum : a+b+c+d+e = 0) : 1/4 ≤ k := by
  have h := Pentagon.obstruction a b c d e ha hb hc hd he ab bc cd de ea
  rw [sum,norm_zero] at h
  linarith

variable (ab : ⟪a,b⟫_ℝ = -(1/2)) (bc : ⟪b,c⟫_ℝ = -(1/2))
  (cd : ⟪c,d⟫_ℝ = -(1/2)) (de : ⟪d,e⟫_ℝ = -(1/2)) (ea : ⟪e,a⟫_ℝ = -(1/2))
include ab bc cd de ea

theorem five_residual : 29/210 ≤ ‖a+b+c+d+e‖ := by
  have fit {u v : V} (h : ⟪u,v⟫_ℝ = -(1/2)) : |Pentagon.err u v| ≤ 0 := by
    simp [Pentagon.err,h]
  have h := Pentagon.obstruction a b c d e ha hb hc hd he
    (fit ab) (fit bc) (fit cd) (fit de) (fit ea)
  linarith only [h]

theorem five_no (sum : a+b+c+d+e = 0) : False := by
  have h := five_residual a b c d e ha hb hc hd he ab bc cd de ea
  rw [sum,norm_zero] at h
  norm_num at h

assert_kernel_only five_gap
assert_kernel_only five_residual
assert_kernel_only five_no

end TetraStereo.Combinatorics.UniversalStereo.MolIdeal
