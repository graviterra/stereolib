import TetraStereo.Engine.RingRotorSplitMatrixResponse
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Summable cell errors give a scalar limit in the time-dependent observation -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Joint
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L)
include J


variable {V : ℕ → Plane} (hv : Summable (fun j => ‖V j‖ / ‖S.P (j+1) a‖))
include hv

theorem summable :
    Summable (fun j => H.inverseRow L (j+1) (V j)) := by
  obtain ⟨C,_,hc,_⟩ := J.uniform
  refine (hv.mul_left C).of_norm_bounded fun j => ?_
  refine ((H.inverseRow L (j+1)).le_opNorm (V j)).trans ?_
  exact (mul_le_mul_of_nonneg_right (hc (j+1)).2 (norm_nonneg _)).trans_eq (by ring)

theorem correction (u : Plane) :
    Tendsto (fun n => S.readRow a n (u + ∑ j ∈ range n,
      ((-1:ℝ)^(j+1)) • H.inverse (j+1) (V j)))
      atTop (𝓝 (L u + ∑' j, H.inverseRow L (j+1) (V j))) := by
  obtain ⟨C,hC,hc⟩ := H.relative_bound J.ne J.slow
  let K := 2*(1+α)/α
  have hα := H.friction
  have hk : 0 ≤ K := by unfold K; positivity
  let Y := fun j => ((-1:ℝ)^(j+1)) • H.inverse (j+1) (V j)
  let f := fun n j : ℕ => if j < n then S.readRow a n (Y j) else 0
  let g := fun j => H.inverseRow L (j+1) (V j)
  have ht : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j)) := by
    intro j
    have he : L (Y j) = g j := by simp [g,Y,Planar.inverseRow]
    rw [← he]
    apply (J.read_limit (Y j)).congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    exact (if_pos hn).symm
  have hb : ∀ n j, ‖f n j‖ ≤ K*C * (‖V j‖ / ‖S.P (j+1) a‖) := by
    intro n j
    unfold f
    split
    next hj =>
      rw [Real.norm_eq_abs]
      refine (H.readBound J.ne n (Y j)).trans ?_
      rw [mul_assoc K]
      refine mul_le_mul_of_nonneg_left ((hc (j+1) n hj (Y j)).trans_eq ?_) hk
      simp [relative,Y,H.cancel_right,norm_smul]
    next => rw [norm_zero]; positivity
  have hs := tendsto_tsum_of_dominated_convergence (hv.mul_left (K*C)) ht
    (Eventually.of_forall hb)
  apply ((J.read_limit u).add hs).congr
  intro n
  rw [map_add,map_sum,tsum_eq_sum (s := range n) (fun j hj => if_neg (mt mem_range.mpr hj))]
  exact congrArg _ (sum_congr rfl fun j hj => if_pos (mem_range.mp hj))

assert_kernel_only summable
assert_kernel_only correction
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
