import TetraStereo.Engine.RingRotorSplitMatrixRotOsc

/-! # Exact convergence criterion for the sum of projected oscillations -/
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


def width (D : Panel) (p : ℝ) (n : ℕ) := D.radius n * ((n+1:ℕ):ℝ)^(p/2)
def radiusStar (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ) := ∑' n, D.osc H L n

variable {C : ℝ} (F : Regular S C)
include F

theorem osc_upper (n : ℕ) :
    D.osc H L n ≤ 4*C*(D.radius n*‖H.inverseRow L (n+1)‖) :=
  csSup_le ⟨_,D.zero_mem n⟩ (D.diff_bound F n)

include J

theorem osc_lower (n : ℕ) :
    D.radius n / ‖S.P (n+1) a‖ ≤ 2*C * D.osc H L n := by
  obtain ⟨r,hr⟩ := D.center n
  have hp := H.nonzero (n+1) J.ne
  have hc := F.pos
  rcases (D.nonneg n).eq_or_lt with hz|hz
  · rw [← hz,zero_div]
    exact mul_nonneg (by positivity) (D.osc_nonneg F _)
  let t := D.radius n / (2*C*‖S.P (n+1) a‖)
  have ht : 0 < t := by unfold t; positivity
  have hi : C * (|t| * ‖S.P (n+1) a‖) < D.radius n - ‖r.ofLp-r.ofLp‖ := by
    rw [abs_of_pos ht,sub_self,norm_zero,sub_zero]
    unfold t
    field_simp
    linarith
  obtain ⟨y,hy,he⟩ := displace J D F hr hi
  have hm : t ∈ D.differences H L n := ⟨r,y,r,hy,hr,by rw [he,add_sub_cancel_left]⟩
  have hh := D.osc_max F hm
  rw [abs_of_pos ht] at hh
  exact le_trans (le_of_eq (show D.radius n / ‖S.P (n+1) a‖ = 2*C*t by
    unfold t; field_simp)) (mul_le_mul_of_nonneg_left hh (by positivity))

theorem osc_iff {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c)) :
    Summable (D.osc H L) ↔ Summable (D.width p) := by
  unfold width
  rw [← J.mesh_iff hc ht D.radius]
  constructor
  · intro h
    exact Summable.of_nonneg_of_le (fun n => div_nonneg (D.nonneg _) (norm_nonneg _))
      (osc_lower J D F) (h.mul_left (2*C))
  · intro h
    exact Summable.of_nonneg_of_le (D.osc_nonneg F) (D.osc_upper F)
      (((J.strength_iff D.radius D.nonneg).mpr h).mul_left (4*C))

assert_kernel_only osc_lower
assert_kernel_only osc_iff
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
