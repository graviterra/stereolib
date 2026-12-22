import TetraStereo.Engine.RingRotorSplitMatrixLoss

/-! # Fubini and positivity for a common smoothing mechanism -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp


def blend (s : ℝ) (f g : ℝ → ℝ) (x : ℝ) := ∫ z, g z * f (x-s*z)

structure Piece (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  int : Integrable f
  pos : ∀ x, 0 ≤ f x

namespace Piece
variable {f g : ℝ → ℝ} (F : Piece f) (G : Piece g)
include F

theorem shift (t : ℝ) : Piece (fun x => f (x+t)) :=
  ⟨F.meas.comp (measurable_id'.add_const _),F.int.comp_add_right _,fun _ => F.pos _⟩

include G
theorem fused (s : ℝ) :
    Integrable (fun v : ℝ × ℝ => g v.2 * f (v.1 - s*v.2)) (volume.prod volume) := by
  have hm := F.meas
  have hn := G.meas
  rw [integrable_prod_iff' (by fun_prop)]
  refine ⟨Eventually.of_forall (fun z => (F.int.comp_sub_right (s*z)).const_mul (g z)),?_⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (G.pos _) (F.pos _)),
    integral_const_mul,integral_sub_right_eq_self]
  exact G.int.mul_const _

theorem slices (s : ℝ) :
    ∀ᵐ x : ℝ, Integrable (fun z => g z * f (x-s*z)) :=
  (F.fused G s).prod_right_ae

theorem pool (s : ℝ) : Piece (blend s f g) := by
  have hm := F.meas
  have hn := G.meas
  refine ⟨?_,(F.fused G s).integral_prod_left,fun x =>
    integral_nonneg (fun z => mul_nonneg (G.pos _) (F.pos _))⟩
  have h : Measurable (fun v : ℝ × ℝ => g v.2 * f (v.1-s*v.2)) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem total (s : ℝ) : (∫ x, blend s f g x) = (∫ x, f x) * ∫ z, g z := by
  have he := F.fused G s
  unfold blend
  rw [← integral_prod _ he,integral_prod_symm _ he]
  simp only [integral_const_mul,integral_sub_right_eq_self,integral_mul_const]
  exact mul_comm _ _

assert_kernel_only slices
assert_kernel_only pool
assert_kernel_only total
end Piece
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
