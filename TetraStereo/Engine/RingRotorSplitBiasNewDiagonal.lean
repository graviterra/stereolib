import TetraStereo.Engine.RingRotorSplitBiasNewScore

/-! # Two finite differences along the diagonal identifying the score -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x : ℝ}

def diagonal (x s : ℝ) :=
  (1+2*x/(x+√(x^2+2*(s*x))))/(x+√(x^2+2*(s*x))+s)

theorem diagonal_zero (hx : 0 < x) : diagonal x 0 = 1/x := by
  simp only [diagonal,zero_mul,mul_zero,add_zero,sqrt_sq hx.le]
  field_simp
  ring

theorem diagonal_form (hx : 0 < x) (hs : 0 < s) :
    (1-2*x/(x+√(x^2+2*(s*x))+s))/s = diagonal x s := by
  have he := sq_sqrt (show 0 ≤ x^2+2*(s*x) by positivity)
  unfold diagonal
  field_simp
  rw [show x^2+2*(s*x) = x*(x+2*s) by ring] at he
  nlinarith

theorem diagonal_derivative (hx : 0 < x) :
    HasDerivAt (diagonal x) (-(5/(4*x^2))) 0 := by
  let b := fun t : ℝ => x+√(x^2+2*(t*x))
  have hb : b 0 = 2*x := by simp [b,sqrt_sq hx.le,two_mul]
  have hd : HasDerivAt b 1 0 := by
    have h := (((((hasDerivAt_id' (0:ℝ)).mul_const x).const_mul 2).const_add (x^2)).sqrt
      (by dsimp; positivity)).const_add x
    convert h using 1
    simp only [zero_mul,mul_zero,add_zero,sqrt_sq hx.le]
    field_simp
  have hp := (hasDerivAt_const (0:ℝ) (2*x)).div hd (by rw [hb]; positivity)
  have hh := (hp.const_add 1).div (hd.add (hasDerivAt_id' 0)) (by
    simp only [Pi.add_apply,hb]; positivity)
  convert hh using 1
  simp only [Pi.add_apply,Pi.div_apply,hb,add_zero]
  field_simp
  ring

theorem diagonal_square (hx : 0 < x) :
    Tendsto (fun s => 2*(diagonal x s-diagonal x (2*s))/s) (𝓝[>] 0)
      (𝓝 (5/(2*x^2))) := by
  have h := diagonal_derivative hx
  have h' := h.comp_of_eq 0 (show HasDerivAt (fun u : ℝ => 2*u) 2 0 by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul 2) (by simp)
  have ht := ((h.sub h').const_mul 2).tendsto_slope_zero_right
  simp only [Function.comp_def,Pi.sub_apply,zero_add,mul_zero,sub_self,sub_zero,smul_eq_mul] at ht
  rw [show 2*(-(5/(4*x^2)) - -(5/(4*x^2))*2) = 5/(2*x^2) by ring] at ht
  exact ht.congr' (Eventually.of_forall fun u => by ring)

theorem Process.diagonal_diff (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) :
    (∫ ω, Clock.diff s (combined x ω) ∂P.law x) = diagonal x s := by
  have hi := Integrable.of_integral_ne_zero ((P.combined_lap hx hs).trans_ne (by positivity))
  unfold Clock.diff
  rw [integral_div,integral_sub (integrable_const _) hi,P.combined_lap hx hs,
    integral_const,probReal_univ,one_smul,diagonal_form hx hs]

theorem Process.diagonal_sq (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) :
    (∫ ω, Clock.diff s (combined x ω)^2 ∂P.law x) =
      2*(diagonal x s-diagonal x (2*s))/s := by
  have h (u) (hu : 0 < u) : Integrable (fun ω => Clock.diff u (combined x ω)) (P.law x) := by
    apply Integrable.of_integral_ne_zero
    rw [P.diagonal_diff hx hu,diagonal]
    positivity
  have h₂ := mul_pos two_pos hs
  rw [← P.diagonal_diff hx hs,← P.diagonal_diff hx h₂,
    ← integral_sub (h _ hs) (h _ h₂),← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with ω
  unfold Clock.diff
  rw [show -(2*s*combined x ω) = -(s*combined x ω) + -(s*combined x ω) by ring,exp_add]
  field_simp
  ring

assert_kernel_only diagonal_square
assert_kernel_only Process.diagonal_sq
end TetraStereo.Engine.RingSaddle.Wiener
