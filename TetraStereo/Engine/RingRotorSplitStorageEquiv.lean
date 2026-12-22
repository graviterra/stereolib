import TetraStereo.Engine.RingRotorSplitStorageIncomp

/-! # Bounded reporting errors at finite weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι Ω : Type*} [MeasurableSpace Ω] {S : Schedule ι}

lemma timing (S : Schedule ι) (n : ℕ) :
    scale S (n+1) = -(S.a (n+1) / S.b 0) *
      ∏ k ∈ range n, -(S.a (k+1) / S.b (k+1)) := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [show scale S (n+2) = scale S (n+1) * -(S.a (n+2)/S.b (n+1))
      from prod_range_succ _ _, ih,prod_range_succ]
    ring

lemma exposure_formula (ha : ∀ n, S.a n ≠ 0) (i : ι) (n : ℕ) :
    S.exposure i n = -(S.b 0) * load S i n := by
  unfold load amplitudeCell size damp Schedule.exposure
  rw [timing]
  have hb := S.hb 0
  have hc := S.hb (n+1)
  have hd := ha (n+1)
  have he := S.hn i (n+1)
  field_simp

namespace Sensor
variable [Fintype ι] (R : Sensor ι Ω) (τ : Measure Ω) [SFinite τ]

theorem preserve (hm : S.Regular) (u v : Phase ι) (h : S.kept u = S.kept v) :
    Class (R.law τ S u) (R.law τ S v) := by
  have he (z : Phase ι) : R.law τ S z = ((S.law z).prod τ).map R.report := by
    have hh := Measure.map_prod_map (white (ι × ℕ)) τ (S.measurable_positions z hm) measurable_id
    rw [Measure.map_id] at hh
    rw [Schedule.law,hh,Measure.map_map R.meas ((S.measurable_positions z hm).prodMap measurable_id)]
    rfl
  rw [he,he]
  have h₁ := (S.kept_iff u v hm).1.mpr h
  have h₂ := (S.kept_iff v u hm).1.mpr h.symm
  exact ⟨(h₁.prod .rfl).map R.meas,(h₂.prod .rfl).map R.meas⟩

theorem equal_midpoint (hm : S.Regular) (u v : Phase ι) (h : mid S 0 u = mid S 0 v) :
    Class (R.law τ S u) (R.law τ S v) :=
  R.preserve τ hm u v (funext fun i => congrFun h i)

theorem finite_energy (hm : S.Regular) (ha : ∀ n, S.a n ≠ 0)
    (h : Summable (fun n => scale S (n+1) ^ 2))
    (C : ℝ) (hc : ∀ i n, |1 + damp S i n| ≤ C * |size S i n|)
    (u v : Phase ι) : Class (R.law τ S u) (R.law τ S v) := by
  apply R.preserve τ hm u v
  funext i
  exfalso
  apply i.2
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (h.mul_left ((|S.b 0| * C)^2))
  have hs : 0 < |size S i n| := abs_pos.mpr (mul_ne_zero (S.hb _) (S.hn _ _))
  have he : |load S i n| ≤ C * |scale S (n+1)| := by
    rw [load,abs_div,amplitudeCell,abs_mul,div_le_iff₀ hs]
    rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (hc i n) (abs_nonneg _)
  have hx : |S.exposure i n| ≤ |S.b 0| * C * |scale S (n+1)| := by
    rw [exposure_formula ha,abs_mul,abs_neg,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2

assert_kernel_only equal_midpoint
assert_kernel_only finite_energy
end Sensor
end TetraStereo.Engine.RingSaddle.Split.Storage
