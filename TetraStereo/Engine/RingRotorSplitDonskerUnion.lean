import TetraStereo.Engine.RingRotorSplitDonskerMax

/-! # Mesh approximation with error probability bounded by a constant over mesh size -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

def bad (X : ℕ → Ω → ℝ) (m n : ℕ) (v ε : ℝ) :=
  ⋃ j ∈ Finset.range m, excursion (fun i => X (j*(n/m)-1+i)) (ε * √(n*v)) (2*(n/m))

omit [IsProbabilityMeasure μ] in
theorem excursion_meas (hm : ∀ i, Measurable (X i)) (h : ℝ) (n : ℕ) :
    MeasurableSet (excursion X h n) := by
  unfold excursion
  simp only [setOf_exists]
  refine MeasurableSet.iUnion fun k => ?_
  by_cases hk : k ≤ n
  · simp only [hk,true_and]
    exact measurableSet_lt measurable_const (Finset.measurable_fun_sum _ (fun i _ => hm i)).abs
  simp [hk]

omit [IsProbabilityMeasure μ] in
theorem bad_meas (hx : ∀ i, Measurable (X i)) (m n : ℕ) (v ε : ℝ) :
    MeasurableSet (bad X m n v ε) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    excursion_meas (fun _ => hx _) _ _

theorem bad_bound (H : Clock μ X K v) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {ε : ℝ}
    (he : 0 < ε) :
    μ.real (bad X m n v ε) ≤ (16*K^4/(ε^4*v^2))/m := by
  have hv := H.nondegenerate
  have hb (j : ℕ) (_ : j ∈ Finset.range m) :=
    excursion_bound (clock_shift H (j*(n/m)-1)) (by positivity : 0 < ε * √(n*v)) (2*(n/m))
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  have hq : (m:ℝ)*(↑(n/m:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n m
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_pow,
    show (√(n*v))^4 = ((n:ℝ)*v)^2 by rw [show (4:ℕ)=2*2 from rfl,pow_mul,sq_sqrt (by positivity)]]
  push_cast
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 2)
    (by positivity : 0 ≤ K^4)]

assert_kernel_only bad_bound
end TetraStereo.Engine.RingSaddle.Width
