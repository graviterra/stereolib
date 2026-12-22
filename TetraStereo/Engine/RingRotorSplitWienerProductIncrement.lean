import TetraStereo.Engine.RingRotorSplitWienerProductEvent
import TetraStereo.Engine.RingRotorSplitPoissonMeshIncrement

/-!
# Extending the grid limit with a second Laplace parameter

The additional discount records the time between the earlier extremum
and completion of the range. Every grid-level discount is bounded by one.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {C : ℝ}

variable {s t q : ℝ}

def legDiscount (B : ℝ → Ω → ℝ) (C t : ℝ) (ω : Ω) :=
  exp (-(t * (time B C ω - earlier B C ω)))

omit m in
theorem increment_eq (B : ℝ → Ω → ℝ) (q C : ℝ) (ht : 0 < t) (ω : Ω) :
    increment B (√(2*t)) q C ω = exp (-(t * (time B C ω - time B q ω))) := by
  rw [increment,sq_sqrt (by positivity)]
  congr 1
  ring

omit [IsProbabilityMeasure μ] in
theorem Process.increment_meas (P : Process μ ℱ B) (k q C : ℝ) :
    Measurable (increment B k q C) :=
  ((((P.time_meas C).sub (P.time_meas q)).mul measurable_const).div_const _).neg.exp

theorem Process.increment_bound (P : Process μ ℱ B) (k : ℝ) (hq : q ≤ C) :
    ∀ᵐ ω ∂μ, ‖increment B k q C ω‖ ≤ 1 := by
  filter_upwards [P.path] with ω hw
  have hx : time B q ω ≤ time B C ω := hw.hit_mono hq
  rw [Real.norm_eq_abs,increment,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)) (by norm_num))

theorem Process.leg_int (P : Process μ ℱ B) (hc : 0 < C) (ht : 0 < t) :
    Integrable (legDiscount B C t) μ := by
  have hm : AEMeasurable (legDiscount B C t) μ :=
    (aemeasurable_const.mul ((P.time_meas C).aemeasurable.sub (P.earlier_meas hc))).neg.exp
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [P.path,P.last_turn hc,(P.restart hc).valid hc] with ω hw hh hv
  rw [Real.norm_eq_abs,legDiscount,abs_of_pos (exp_pos _),exp_le_one_iff,earlier,hh.1]
  exact neg_nonpos.mpr (mul_nonneg ht.le (sub_nonneg.mpr (hw.hit_mono hv.below.le)))

theorem Process.prior_leg (P : Process μ ℱ B) (hc : 0 < C) (ht : 0 < t) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => increment B (√(2*t)) (priorLevel B C n ω) C ω)
      atTop (𝓝 (legDiscount B C t ω)) := by
  filter_upwards [P.prior_time hc] with ω hw
  simp only [increment_eq B _ _ ht]
  exact (((hw.const_sub (time B C ω)).const_mul t).neg).rexp

theorem Process.joint_limit (P : Process μ ℱ B) (hc : 0 < C) (hs : 0 < s) (ht : 0 < t)
    (h : ∀ q ∈ Ioo 0 C, ∀ A, MeasurableSet[switchData B C] A →
      (∫ ω in A, exp (-(s*time B q ω)) * increment B (√(2*t)) q C ω ∂μ) =
        ∫ ω in A, lap (rates q (ranges B q) ω) s * increment B (√(2*t)) q C ω ∂μ)
    (A : Set Ω) (ha : MeasurableSet[switchData B C] A) :
    (∫ ω in A, exp (-(s*earlier B C ω)) * legDiscount B C t ω ∂μ) =
      ∫ ω in A, lap (rates 0 (ranges B C) ω) s * legDiscount B C t ω ∂μ := by
  let I := fun n j => increment B (√(2*t)) (priorGrid C n j) C
  let X := fun n j ω => exp (-(s*time B (priorGrid C n j) ω)) * I n j ω
  let Y := fun n j ω => lap (rates (priorGrid C n j) (ranges B (priorGrid C n j)) ω) s * I n j ω
  have hi (n j : ℕ) : Measurable (I n j) := P.increment_meas _ _ _
  have hx (n j : ℕ) : Measurable (X n j) :=
    ((P.exp_seen _ _).mono (P.history_sub _) le_rfl).mul (hi n j)
  have hy (n j : ℕ) : Measurable (Y n j) :=
    ((P.clock_seen (priorGrid_mem hc n j).1 hs).mono (P.history_sub _) le_rfl).mul (hi n j)
  refine select_limit (P.data_restart hc).sub ha (P.turnCell_seen hc) hx hy ?_ ?_
    (fun n j => h _ (priorGrid_mem hc n j)) ?_ ?_
  · intro n j
    filter_upwards [P.exp_bound (priorGrid C n j) hs,
      P.increment_bound (√(2*t)) (priorGrid_mem hc n j).2.le] with ω hx' hi'
    rw [show X n j ω = _ from rfl,norm_mul]
    exact mul_le_one₀ hx' (norm_nonneg _) hi'
  · intro n j
    filter_upwards [clock_bound (μ := μ) B (priorGrid C n j) hs,
      P.increment_bound (√(2*t)) (priorGrid_mem hc n j).2.le] with ω hy' hi'
    rw [show Y n j ω = _ from rfl,norm_mul]
    exact mul_le_one₀ hy' (norm_nonneg _) hi'
  · filter_upwards [P.prior_time hc,P.prior_leg hc ht] with ω hw hv
    exact ((hw.const_mul s).neg).rexp.mul hv
  · filter_upwards [P.prior_lap hc hs,P.prior_leg hc ht] with ω hw hv
    exact hw.mul hv

assert_kernel_only Process.leg_int
assert_kernel_only Process.joint_limit
end TetraStereo.Engine.RingSaddle.Wiener
