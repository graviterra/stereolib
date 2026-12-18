import TetraStereo.Combinatorics.UniversalMolClarXYZInverse
import Mathlib.Analysis.Convex.Cone.Extension

/-! # Extending a bounded real statistic from the range of a finite experiment -/
namespace TetraStereo.Clar.XYZ
open Finset Matching Four
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {H : Type*} [AddCommGroup H] [Module ℝ H] {K : ℝ}

theorem mass_scale (x : ℝ) (f : Bits I → ℂ) : mass (x • f) = |x| * mass f := by
  simp only [mass,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_sum]

theorem mass_add (f g : Bits I → ℂ) : mass (f + g) ≤ mass f + mass g := by
  unfold mass
  rw [←sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_add_le _ _

theorem extend (T : H →ₗ[ℝ] (Bits I → ℂ)) (inj : Function.Injective T)
    (B : H →ₗ[ℝ] ℝ) (p : 0 ≤ K) (h : ∀ x, B x ≤ K * mass (T x)) :
    ∃ g : (Bits I → ℂ) →ₗ[ℝ] ℝ, (∀ x, g (T x) = B x) ∧ ∀ y, |g y| ≤ K * mass y := by
  let e := LinearEquiv.ofInjective T inj
  let f := B.comp e.symm.toLinearMap
  have k (z : T.range) : f z ≤ K * mass (z : Bits I → ℂ) := by
    have w := h (e.symm z)
    have l : T (e.symm z) = z.val :=
      congrArg (fun u : T.range => u.val) (e.apply_symm_apply z)
    rw [l] at w
    exact w
  obtain ⟨g,eq,d⟩ := exists_extension_of_le_sublinear ⟨T.range,f⟩ (fun z => K * mass z)
    (fun x hx z => by dsimp only;rw [mass_scale,abs_of_pos hx,mul_left_comm])
    (fun x y => by rw [←mul_add];exact mul_le_mul_of_nonneg_left (mass_add x y) p) k
  refine ⟨g,fun x => ?_,fun y => abs_le.mpr ⟨?_,d y⟩⟩
  · have t := eq (e x)
    change g (T x) = B (e.symm (e x)) at t
    rwa [e.symm_apply_apply] at t
  have l := d (-y)
  rw [map_neg,show mass (-y) = mass y by simp [mass]] at l
  exact neg_le.mp l

assert_kernel_only extend
end
end TetraStereo.Clar.XYZ
