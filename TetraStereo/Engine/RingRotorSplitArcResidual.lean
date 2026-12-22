import TetraStereo.Engine.RingRotorSplitArcAnchor
import TetraStereo.Engine.RingRotorSplitWienerProcess

/-! # Mean-square comparison of a local velocity error with its two observed anchors -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.Experiment
open Launch.FiniteShift
variable {ι : Type} [Fintype ι] (E : Experiment ι)

/-- Average over one common bath, including the two anchor errors. -/
def mse (l s r a b : ℝ) :=
  ∫ w, (E.Z s w - (a * E.Z l w + b * E.Z r w))^2 ∂standard (ι ⊕ ι)

theorem mse_eq (l s r a b : ℝ) :
    E.mse l s r a b = 1 + (a^2+b^2+2*a*b*E.covariance l r)
      - 2*a*E.covariance l s - 2*b*E.covariance s r := by
  let h := fun i => E.vector s i - (a*E.vector l i + b*E.vector r i)
  have hz (w) : E.Z s w - (a*E.Z l w + b*E.Z r w) = score h w := by
    unfold Z score h
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hp : 0 ≤ Launch.FiniteShift.energy h := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold mse
  simp_rw [hz]
  rw [(Wiener.moments (measurable_score h) hp (score_law h)).2.2,
    ← E.quadratic, ← E.vector_inner, ← E.vector_inner, ← E.vector_energy s]
  unfold Launch.FiniteShift.energy h
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A bound using three log-precision losses. No mesh derivative or
spectral gap is needed. The directions of the two turns play no role. -/
theorem mse_le (l s r : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2+b^2 = 1) :
    E.mse l s r a b ≤ 2 + 4*a*b*exp (-E.loss l r)
      - 2*a*(exp (-E.loss l s)/(1+exp (l-s)))
      - 2*b*(exp (-E.loss s r)/(1+exp (s-r))) := by
  rw [E.mse_eq,hab]
  have h₁ := mul_le_mul_of_nonneg_left (E.covariance_bounds l r).2
    (show 0 ≤ 2*a*b by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (E.covariance_bounds l s).1
    (show 0 ≤ 2*a by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (E.covariance_bounds s r).1
    (show 0 ≤ 2*b by positivity)
  linarith only [h₁,h₂,h₃]

assert_kernel_only mse_eq
assert_kernel_only mse_le
end TetraStereo.Engine.RingSaddle.Spectral.Experiment
