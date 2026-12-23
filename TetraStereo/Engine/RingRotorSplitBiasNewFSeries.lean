import TetraStereo.Engine.RingRotorSplitBiasNewFTest

/-! # A grid spacing bound independent of the sample size -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

def charge (C c : ℝ) (j : ℤ) := |(j:ℝ)| * exp (C - c*|(j:ℝ)|^P.κ)

theorem charge_summable (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (P.charge C c) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/P.κ)
  have h : 1 < P.κ*n-1 := by
    have := (div_lt_iff₀ P.small).mp hn
    linarith
  refine Summable.of_nonneg_of_le (fun j => show 0 ≤ P.charge C c j by
    unfold charge; positivity) ?_
      ((Real.summable_abs_int_rpow h).mul_left (exp C*(n.factorial:ℝ)/c^n))
  intro j
  let x := |(j:ℝ)|
  change x * exp (C-c*x^P.κ) ≤ exp C*(n.factorial:ℝ)/c^n * x^(-(P.κ*n-1))
  have hx : 0 ≤ x := abs_nonneg _
  rcases hx.eq_or_lt with h₀|h₀
  · rw [← h₀,zero_mul]; positivity
  have hp := Real.pow_div_factorial_le_exp _ (show 0 ≤ c*x^P.κ by positivity) n
  have hr := (div_le_iff₀ (show 0 < (n.factorial:ℝ) by positivity)).mp hp
  rw [mul_pow,← Real.rpow_mul_natCast hx] at hr
  rw [neg_sub,Real.rpow_sub h₀,Real.rpow_one,Real.exp_sub]
  field_simp
  nlinarith

theorem charge_uniform (C : ℝ) {c : ℝ} (hc : 0 < c)
    (I : Finset ℤ) (i : ℤ) :
    (∑ j ∈ I, P.charge C c (i-j)) ≤ ∑' j, P.charge C c j := by
  let f := fun j => i-j
  rw [← Finset.sum_image (s := I) (f := P.charge C c) (g := f)
    (show Set.InjOn f I from fun x _ y _ he => sub_right_injective he)]
  exact (P.charge_summable C hc).sum_le_tsum _ fun _ _ => by unfold charge; positivity

assert_kernel_only charge_uniform
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
