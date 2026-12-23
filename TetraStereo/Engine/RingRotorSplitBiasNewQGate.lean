import TetraStereo.Engine.RingRotorSplitBiasNewQMesh

/-! # A summable bound for all failed dyadic increment tests -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
namespace Dyadic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℚ → Ω → ℝ}
    {C : ℝ} {s t : ℚ} {n m : ℕ}

structure Fourth (μ : Measure Ω) (X : ℚ → Ω → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  meas : ∀ t, Measurable (X t)
  paid : ∀ s t, Integrable (fun w => (X t w-X s w)^4) μ
  bound : ∀ s t, (∫ w, (X t w-X s w)^4 ∂μ) ≤ C*((t:ℝ)-(s:ℝ))^2

def gate (X : ℚ → Ω → ℝ) (n : ℕ) (s t : ℚ) :=
  {w | damping^n ≤ dist (X t w) (X s w)}

def ratio := 1/(2*damping^4)
theorem ratio_pos : 0 < ratio := by norm_num [ratio,damping]
theorem ratio_lt : ratio < 1 := by norm_num [ratio,damping]

variable [IsProbabilityMeasure μ] (H : Fourth μ X C)
include H

theorem Fourth.gate_bound (h : |(t:ℝ)-s| ≤ 1/(2:ℝ)^n) :
    μ.real (gate X n s t) ≤ C * ratio^n / 2^n := by
  have hd := damp_pos
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => by change (0:ℝ) ≤ (_:ℝ)^4; positivity)
    (H.paid s t) ((damping^n)^4)
  apply le_of_mul_le_mul_left _ (show 0 < (damping^n)^4 by positivity)
  have hp : gate X n s t ⊆ {w | (damping^n)^4 ≤ (X t w-X s w)^4} := by
    intro w hw
    have huw : damping^n ≤ dist (X t w) (X s w) := hw
    rw [Real.dist_eq] at huw
    exact (pow_le_pow_left₀ (by positivity) huw 4).trans_eq (Even.pow_abs (by decide : Even 4) _)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hp) (by positivity)).trans
    (hm.trans ((H.bound s t).trans ?_))
  rw [← sq_abs ((t:ℝ)-s)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) H.pos.le).trans_eq ?_
  rw [ratio,div_pow 1 (2*damping^4),mul_pow,one_pow,← pow_mul damping,← pow_mul damping,mul_comm 4 n]
  field_simp

def failed (X : ℚ → Ω → ℝ) (m n : ℕ) :=
  ⋃ i ∈ cells m n, gate X n (point n i) (point n (i+1))

theorem Fourth.failed_bound (m n : ℕ) :
    μ.real (failed X m n) ≤ 2*m*C * ratio^n := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have ht (i : ℤ) := H.gate_bound (n := n) (s := point n i) (t := point n (i+1))
    (by rw [step,abs_of_nonneg (by positivity)])
  refine (Finset.sum_le_sum (fun i _ => ht i)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,cardinal]
  field_simp

assert_kernel_only Fourth.gate_bound
assert_kernel_only Fourth.failed_bound
end Dyadic
end TetraStereo.Engine.RingSaddle.Wiener
