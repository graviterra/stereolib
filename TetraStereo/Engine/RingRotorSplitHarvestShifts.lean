import TetraStereo.Engine.RingRotorSplitHarvestCoin

/-! # Uniform cost of the four laboratory-row changes used for rounding -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
open GaussianBound
open Split.Storage (unpack refresh refresh_meas nearest nearest_meas white_row)
open Split.Storage.Device (resample putRow put_meas earned waiting wait_eq waiting_meas spending
  close_grid mass cube cube_spending)

variable {μ : Measure (Bath (Fin 2))} [IsProbabilityMeasure μ]

variable (D : Panel) {S : Model (Fin 2)} {ρ α σ h W p : ℝ} {axis : ℕ → Plane}

def target (n : ℕ) (b : Fin 2 → Bool) : Plane :=
  WithLp.toLp 2 fun i => if b i then D.radius n else 0

def nudge (S : Model (Fin 2)) (n : ℕ) (b : Fin 2 → Bool) :=
  ((S.noise n).symm ((S.B n).symm (D.target n b))).ofLp

theorem target_le (hW : ∀ n, D.radius n ≤ W) (n) (b) : ‖D.target n b‖ ≤ 2*W := by
  have hp := (D.nonneg n).trans (hW n)
  have hf (i : Fin 2) : ‖D.target n b i‖ ≤ W := by
    change ‖if b i then D.radius n else (0:ℝ)‖ ≤ W
    split
    · rw [Real.norm_of_nonneg (D.nonneg _)]
      exact hW _
    simpa using hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hf 0) 2,
    pow_le_pow_left₀ (norm_nonneg _) (hf 1) 2]

variable (H : S.Planar ρ α σ axis) (hh : 0 < h)
  (hB : ∀ n v, (S.B (n+1)).symm v = h⁻¹ • (v + S.R (n+1) v))
  (hW : ∀ n, D.radius n ≤ W)
include H hh hB hW

theorem nudge_bound (n) (b) (I : Finset (Fin 2)) :
    ∑ i ∈ I, D.nudge S (n+1) b i ^ 2 ≤ (h⁻¹*(4*W)/σ)^2 := by
  let v := D.target (n+1) b
  let z := (S.noise (n+1)).symm ((S.B (n+1)).symm v)
  have hz : ‖z‖ ≤ h⁻¹ * (4*W) / σ := by
    rw [le_div_iff₀ H.amplitude,mul_comm,← Real.norm_of_nonneg H.amplitude.le,← norm_smul,
      ← H.bath]
    unfold z
    rw [ContinuousLinearEquiv.apply_symm_apply,hB,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hh).le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (inv_pos.mpr hh).le
    linarith [(H.limits n v).2,show ‖v‖ ≤ 2 * W from D.target_le hW _ _]
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun _ _ _ => sq_nonneg _)

assert_kernel_only nudge_bound
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
