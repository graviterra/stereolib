import TetraStereo.Engine.RingRotorSplitBiasNewRKernel

/-! # The actual two-anchor approximation error on a common bath -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)

theorem cross (s t : ℝ) :
    (∫ ω, E.Z s ω * E.Z t ω ∂μ) = E.covariance s t := by
  have hs := E.unit_moments s
  have ht := E.unit_moments t
  have he := (E.pair_moments s t 1 1).2
  have hh (ω) : (1*E.Z s ω + 1*E.Z t ω)^2 =
      E.Z s ω ^ 2 + E.Z t ω ^ 2 + 2 * (E.Z s ω * E.Z t ω) := by ring
  simp_rw [hh] at he
  erw [integral_add (hs.1.integrable_sq.add ht.1.integrable_sq)
    ((hs.1.integrable_mul ht.1).const_mul 2),integral_add hs.1.integrable_sq ht.1.integrable_sq,
    integral_const_mul,hs.2,ht.2] at he
  simp only [Pi.mul_apply] at he
  linarith

def error (l r c s : ℝ) (ω : Ω) :=
  E.Z s ω - (leftWeight (s-c)*E.Z l ω + rightWeight (s-c)*E.Z r ω)

theorem error_lp (l r c s : ℝ) : MemLp (E.error l r c s) 2 μ :=
  (E.unit_moments s).1.sub (E.pair_moments l r _ _).1

theorem mse (l s r a b : ℝ) :
    (∫ ω, (E.Z s ω - (a * E.Z l ω + b * E.Z r ω))^2 ∂μ) =
      1 + (a^2+b^2+2*a*b*E.covariance l r)
        - 2*a*E.covariance l s - 2*b*E.covariance s r := by
  have hs := E.unit_moments s
  have hm := E.pair_moments l r a b
  have hl := (E.unit_moments l).1.integrable_mul hs.1
  have hr := hs.1.integrable_mul (E.unit_moments r).1
  have he (ω) : (E.Z s ω - (a * E.Z l ω + b * E.Z r ω))^2 =
      E.Z s ω ^ 2 + (a*E.Z l ω+b*E.Z r ω)^2 -
      2*a*(E.Z l ω*E.Z s ω) - 2*b*(E.Z s ω*E.Z r ω) := by ring
  simp_rw [he]
  erw [integral_sub ((hs.1.integrable_sq.add hm.1.integrable_sq).sub (hl.const_mul _))
    (hr.const_mul _),integral_sub (hs.1.integrable_sq.add hm.1.integrable_sq) (hl.const_mul _),
    integral_add hs.1.integrable_sq hm.1.integrable_sq,integral_const_mul,integral_const_mul,
    E.cross,E.cross,hs.2,hm.2]

theorem error_increment (l r c : ℝ) (h : s < t) :
    (∫ ω, (E.error l r c t ω-E.error l r c s ω)^2 ∂μ) ≤ 4*(t-s)^2 := by
  let a := leftWeight (t-c)-leftWeight (s-c)
  let b := rightWeight (t-c)-rightWeight (s-c)
  have hu := E.pair_moments l r a b
  have hv := E.pair_moments s t (-1) 1
  have hi := ((E.error_lp l r c t).sub (E.error_lp l r c s)).integrable_sq
  have he := integral_mono hi ((hu.1.integrable_sq.add hv.1.integrable_sq).const_mul 2)
    (fun ω => by
      simp only [Pi.add_apply,Pi.sub_apply,error]
      unfold a b
      linarith only [sq_nonneg ((leftWeight (t-c)-leftWeight (s-c))*E.Z l ω +
        (rightWeight (t-c)-rightWeight (s-c))*E.Z r ω + (E.Z t ω - E.Z s ω))])
  erw [integral_const_mul,integral_add hu.1.integrable_sq hv.1.integrable_sq,hu.2,hv.2] at he
  have h₁ : 2*a*b*E.covariance l r ≤ a^2+b^2 := by
    by_cases hp : 0 ≤ a*b
    · linarith only [sq_nonneg (a-b),mul_le_mul_of_nonneg_left (E.covariance_abs l r).2 hp]
    linarith only [sq_nonneg (a+b),mul_le_mul_of_nonpos_left (E.covariance_abs l r).1 (le_of_not_ge hp)]
  have h₂ : 2-2*E.covariance s t ≤ (t-s)^2/2 := mix_gap (sub_nonneg.mpr h.le) _
  have h₃ : a^2+b^2 ≤ (t-s)^2/2 := vector_gap h _
  exact he.trans (by linarith only [h₁,h₂,h₃,sq_nonneg (t-s)])

assert_kernel_only cross
assert_kernel_only mse
assert_kernel_only error_increment
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
