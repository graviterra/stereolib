import TetraStereo.Engine.RingRotorSplitBiasNewQGate

/-! # A single event of all rational limits and all compact dyadic bounds -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
namespace Dyadic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℚ → Ω → ℝ}
    {C : ℝ} {s t : ℚ} {n m : ℕ}

theorem damp_limit : Tendsto (fun n : ℕ => damping^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one damp_pos.le damp_lt

def regular (X : ℚ → Ω → ℝ) := {w |
  (∀ q : ℚ, Tendsto (fun n => X (snap n q) w) atTop (𝓝 (X q w))) ∧
  ∀ m, ∀ᶠ n in atTop, w ∉ failed X m n}

variable [IsProbabilityMeasure μ] (H : Fourth μ X C)
include H

theorem Fourth.approx (q : ℚ) :
    ∀ᵐ w ∂μ, Tendsto (fun n => X (snap n q) w) atTop (𝓝 (X q w)) := by
  have hs : Summable fun n => μ.real (gate X n (snap n q) q) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
      ((summable_geometric_of_lt_one ratio_pos.le ratio_lt).mul_left C)
    intro n
    have hc := H.pos
    have hr := ratio_pos
    exact (H.gate_bound (truncate n q)).trans (div_le_self (by positivity)
      (one_le_pow₀ (by norm_num)))
  filter_upwards [Width.eventual_upper hs] with w hw
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hw,damp_limit.eventually (gt_mem_nhds he)] with n hn hh
  rw [dist_comm]
  exact (lt_of_not_ge hn).trans hh

theorem Fourth.regular : ∀ᵐ w ∂μ, w ∈ Dyadic.regular X := by
  have hu (m : ℕ) : Summable fun n => μ.real (failed X m n) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (H.failed_bound m)
      ((summable_geometric_of_lt_one ratio_pos.le ratio_lt).mul_left (2*m*C))
  exact (ae_all_iff.mpr H.approx).and (ae_all_iff.mpr fun m => Width.eventual_upper (hu m))

assert_kernel_only Fourth.regular
end Dyadic
end TetraStereo.Engine.RingSaddle.Wiener
