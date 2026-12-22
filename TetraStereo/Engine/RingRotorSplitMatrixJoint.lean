import TetraStereo.Engine.RingRotorSplitMatrixInverse
import TetraStereo.Engine.RingRotorSplitMatrixPersistence

/-! # A single functional for the rank-one law and for all restart frames -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

open Real
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ}

structure Joint (H : S.Planar ρ α σ axis) (a : Plane) (L : Plane →L[ℝ] ℝ) : Prop where
  ne : a ≠ 0
  slow : S.Slow a
  unit : L a = 1
  limit : ∀ x, Tendsto (fun n => S.slope a n x) atTop (𝓝 (L x))
  uniform : H.Uniform a L

namespace Turn
variable {φ : ℕ → ℝ}
    (H : S.Planar ρ α σ (fun n => unit (φ n)))
    (hδ : Summable (fun n => |changeAngle φ n|^4))
include H hδ

theorem joint :
    ∃ (a : Plane) (L : Plane →L[ℝ] ℝ) (c : ℝ), 0 < c ∧ Joint H a L ∧
      Tendsto (fun n => ‖S.P n a‖^2 / weight ρ φ n) atTop (𝓝 c) ∧
      S.Axis a L (weight ρ φ) (c*(1+α)^2/σ^2) := by
  obtain ⟨a,ha,hs,c,hc,hm⟩ := reference_limit H hδ
  obtain ⟨L,hu,hl⟩ := H.functional ha hs
  have hσ := H.amplitude
  have hα := H.friction
  refine ⟨a,L,c,hc,⟨ha,hs,hu,hl,H.joint_inverse ha hs hu hl⟩,hm,hu,
    fun _ => exp_pos _,by positivity,H.exposure_limit ha hs hm,fun z hz => ?_⟩
  exact H.finite_remainder ha hs (by simpa only [hz] using hl z)

theorem joint_power {p b : ℝ}
    (ht : Tendsto (fun n : ℕ => energy ρ (changeAngle φ) n - p*log n) atTop (𝓝 b)) :
    ∃ (a : Plane) (L : Plane →L[ℝ] ℝ) (c : ℝ), 0 < c ∧ Joint H a L ∧
      Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => ‖S.T (n+1) a‖^2 / (n:ℝ)^(-p)) atTop
        (𝓝 (c*(1+α)^2/σ^2)) := by
  obtain ⟨a,L,c,hc,hj,he,_⟩ := joint H hδ
  have hh : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 (c*exp (-b))) :=
    (he.mul (weight_power ht)).congr fun n => div_mul_div_cancel₀ (exp_pos _).ne'
  exact ⟨a,L,_,mul_pos hc (exp_pos _),hj,hh,H.exposure_limit hj.ne hj.slow hh⟩

assert_kernel_only joint
assert_kernel_only joint_power
end Turn
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
