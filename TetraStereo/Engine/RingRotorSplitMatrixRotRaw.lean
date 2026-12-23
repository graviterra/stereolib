import TetraStereo.Engine.RingRotorSplitMatrixRotConditional

/-! # The laboratory frame is bi-Lipschitz also for the Cartesian norm -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)

open GaussianBound
open Split.Storage (Class white_volume)
open Split.Storage.Device (putRow put_meas)


lemma cartesian (x y : Plane) :
    ‖x.ofLp-y.ofLp‖ ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 2*‖x.ofLp-y.ofLp‖ := by
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (x-y) i,?_⟩
  have h (i) : ‖(x-y) i‖ ≤ ‖x.ofLp-y.ofLp‖ := norm_le_pi_norm _ i
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h 0) 2,
    pow_le_pow_left₀ (norm_nonneg _) (h 1) 2]

def raw (S : Model (Fin 2)) (n : ℕ) (u : Lab) := (S.cell n (WithLp.toLp 2 u)).ofLp

variable {C : ℝ} (F : Regular S C)
include F

lemma raw_lip (n : ℕ) :
    LipschitzWith ⟨2*C,mul_nonneg zero_le_two F.pos.le⟩ (raw S n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  let a := WithLp.toLp 2 x
  let b := WithLp.toLp 2 y
  exact (cartesian (S.cell n a) (S.cell n b)).1.trans ((F.upper n a b).trans
    ((mul_le_mul_of_nonneg_left (cartesian a b).2 F.pos.le).trans_eq (by
      change C * (2 * ‖x-y‖) = 2*C*‖x-y‖; ring)))

lemma raw_anti (n : ℕ) :
    AntilipschitzWith ⟨2*C,mul_nonneg zero_le_two F.pos.le⟩ (raw S n) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  let a := WithLp.toLp 2 x
  let b := WithLp.toLp 2 y
  exact (cartesian a b).1.trans ((F.lower n a b).trans
    ((mul_le_mul_of_nonneg_left (cartesian (S.cell n a) (S.cell n b)).2 F.pos.le).trans_eq
      (by change C * (2 * ‖raw S n x - raw S n y‖) = 2*C*‖raw S n x - raw S n y‖; ring)))

lemma raw_onto (n : ℕ) : Function.Surjective (raw S n) := by
  intro v
  obtain ⟨x,hx⟩ := F.onto n (WithLp.toLp 2 v)
  exact ⟨x.ofLp,congrArg WithLp.ofLp hx⟩

assert_kernel_only raw_lip
assert_kernel_only raw_anti
assert_kernel_only raw_onto
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
