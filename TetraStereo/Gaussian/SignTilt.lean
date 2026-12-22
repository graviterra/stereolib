import TetraStereo.Gaussian.SignRows
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The change of variables in (6)

R a c T denotes the loss ρ(U_{P ∪ T}) − ρ(U_{P ∪ T} ∩ Zᶜ).
Pairing at the observer coordinate in (3) gives the row sum hitsMisses N (R a c).
-/

noncomputable section
open MeasureTheory Filter Real
namespace GaussianNoise.Sign

variable {ι : Type*} [Fintype ι]

/-- Equation (4), with the shift applied to the thresholds of the prefix. -/
def tiltedRow (R : (ι → ℝ) → ℝ → Finset ι → ℝ) (b : ι → ℝ) (v t : ℝ)
    (y : ι → ℝ) (T : Finset ι) :=
  ∫ c, t * exp (-t * c - t ^ 2 * v / 2) * R (y - t • b) c T

/-- Equation (3) on the product of prefix space and the final observer,
after pairing at the observer coordinate of load -t, for positive t. -/
def rawWeight (R : (ι → ℝ) → ℝ → Finset ι → ℝ) (u : ι → ℝ) (N : Finset ι)
    (t : ℝ) (p : (ι → ℝ) × ℝ) :=
  t * (∏ i, |u i|) * exp (load u p.1 - t * p.2) * hitsMisses N (R p.1 p.2)

variable {R : (ι → ℝ) → ℝ → Finset ι → ℝ} {u b : ι → ℝ} {v t : ℝ} {N : Finset ι}

theorem shifted_load (u y b : ι → ℝ) (t : ℝ) :
    load u (y - t • b) = load u y - t * load u b := by
  simp only [load, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum,
    Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms shifted_load

omit [Fintype ι] in
theorem tilted_sum (y : ι → ℝ)
    (hc : ∀ a T, T ⊆ N →
      Integrable (fun c => t * exp (-t * c - t ^ 2 * v / 2) * R a c T)) :
    hitsMisses N (tiltedRow R b v t y) =
      ∫ c, t * exp (-t * c - t ^ 2 * v / 2) * hitsMisses N (R (y - t • b) c) := by
  unfold hitsMisses tiltedRow
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum]
  · apply integral_congr_ae
    exact ae_of_all _ fun c => by
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      ring
  · intro T hT
    exact (hc _ _ (Finset.mem_powerset.mp hT)).const_mul _

#print axioms tilted_sum

/-- From the product integral (3) to (6), using Fubini, a finite sum and
translation invariance. Both integrability hypotheses are explicit. -/
theorem change_of_variables
    (hr : Integrable (rawWeight R u N t) (volume.prod volume))
    (hc : ∀ a T, T ⊆ N →
      Integrable (fun c => t * exp (-t * c - t ^ 2 * v / 2) * R a c T)) :
    (∫ p, rawWeight R u N t p ∂volume.prod volume) =
      tiltedTransform u b v N (tiltedRow R b v) t := by
  rw [integral_prod _ hr, ← integral_sub_right_eq_self
    (fun a => ∫ c, rawWeight R u N t (a, c)) (t • b)]
  unfold tiltedTransform
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [tilted_sum y hc, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun c => ?_
  dsimp only [rawWeight]
  simp only [shifted_load]
  rw [show load u y - t * load u b - t * c =
      (t ^ 2 * v / 2 - t * load u b) + load u y + (-t * c - t ^ 2 * v / 2) by ring,
      exp_add, exp_add]
  ring

#print axioms change_of_variables

variable [DecidableEq ι]

/-- A negative value in the unshifted integral with exactly three misses. -/
theorem raw_three_negative {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (H : Prefix ν u N (tiltedRow R b v)) (hN : N.card = 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cov : Ω → ℝ}
    (O : Observer μ cov (∑ i, b i) (fun t x => tiltedRow R b v t x N))
    (hr : ∀ t, 0 < t → Integrable (rawWeight R u N t) (volume.prod volume))
    (hc : ∀ t, 0 < t → ∀ a T, T ⊆ N →
      Integrable (fun c => t * exp (-t * c - t ^ 2 * v / 2) * R a c T)) :
    ∀ᶠ t in atTop, 0 < t ∧ (∫ p, rawWeight R u N t p ∂volume.prod volume) < 0 := by
  filter_upwards [H.three_negative hN O v] with t ht
  rw [change_of_variables (b := b) (hr t ht.1) (hc t ht.1)]
  exact ht

#print axioms raw_three_negative

end GaussianNoise.Sign
