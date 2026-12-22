import TetraStereo.Engine.RingRotorSplitMatrixHarmonic

/-! # Exact energy decomposition and the almost sure finite persistence offset -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : ℕ → Ω → ℝ} {l : ℝ}

open Real
variable {ρ d : ℝ} {h : ℕ → ℝ}

def exponent (ρ l ω : ℝ) := ω^2*(1+ρ*l)/(1-ρ*l)

namespace Signs
variable (H : Signs μ R l)
include H

omit [IsProbabilityMeasure μ] in
lemma signed_energy (ρ : ℝ) (h : ℕ → ℝ) (hd : |d| = 1) (n : ℕ) (x : Ω) :
    energy ρ (signedTurn d R h x) n =
      ∑ j ∈ range n, (h j^2 + 2*ρ*h j*memory ρ R h j x) := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    rw [energy_step,ih,sum_range_succ,H.memory_eq ρ h hd]
    have h₂ : signPath d R n x^2 = 1 := by rw [← sq_abs,H.signed hd,one_pow]
    rw [signedTurn,mul_pow,h₂]
    ring

omit [IsProbabilityMeasure μ] in
lemma balance (ρ : ℝ) (h : ℕ → ℝ) (hd : |d| = 1) (n : ℕ) (x : Ω) :
    (1-ρ*l)*energy ρ (signedTurn d R h x) n - (1+ρ*l)*(∑ j ∈ range n, h j^2) =
    2*ρ*((∑ j ∈ range n, innovation ρ l R h j x) -
      (∑ j ∈ range n, h j*(memory ρ R h (j+1) x - memory ρ R h j x))) := by
  rw [H.signed_energy ρ h hd,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [memory,innovation]
  ring

theorem persistence_limit (hp : 0 < ρ) (hr : ρ < 1) (ω : ℝ) (hd : |d| = 1) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, Tendsto (fun n : ℕ =>
      energy ρ (signedTurn d R (amplitude ω) x) n - exponent ρ l ω * log n) atTop (𝓝 c) := by
  obtain ⟨G⟩ := exists_guide hp hr (amplitude_fourth ω)
  have hg : 0 < 1-ρ*l := sub_pos.mpr
    ((mul_le_of_le_one_right hp.le (le_of_abs_le H.mean_bound)).trans_lt hr)
  filter_upwards [H.innovations G] with x hx
  obtain ⟨c,hc⟩ := hx
  have hs : Tendsto (fun n => memory ρ R (amplitude ω) n x) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (H.before_bound G n x).1) G.small
  obtain ⟨b,hb⟩ := partial_summation ω hs
  have ht := (((hc.sub hb).const_mul (2*ρ)).div_const (1-ρ*l)).add
    (tendsto_harmonic_sub_log.const_mul (exponent ρ l ω))
  refine ⟨_,ht.congr fun n => ?_⟩
  have he := H.balance ρ (amplitude ω) hd n x
  rw [amplitude_harmonic] at he
  rw [← he,exponent]
  field_simp
  ring

assert_kernel_only balance
assert_kernel_only persistence_limit
end Signs
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
