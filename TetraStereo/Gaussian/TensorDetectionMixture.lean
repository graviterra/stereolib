import TetraStereo.Gaussian.TensorDetectionMeasure

/-!
# Graviterra — weighted finite mixtures as genuine measures

An indexed mixture may include zero masses. Dividing by a common total
lets the two sides of a signed relation define probability measures on
disjoint subsets of the latent parameter space.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open MeasureTheory Set Filter
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {J : Type v} {s : Finset J} {w : J → ℝ} {c : ℝ}

def mix (p : J → Ω) (s : Finset J) (w : J → ℝ) (c : ℝ) : Measure Ω :=
  ∑ j ∈ s, ENNReal.ofReal (w j / c) • Measure.dirac (p j)

omit [MeasurableSingletonClass Ω] in
theorem mix_prob (p : J → Ω) (nc : 0 < c) (nw : ∀ j ∈ s, 0 ≤ w j)
    (mass : ∑ j ∈ s, w j = c) : IsProbabilityMeasure (mix p s w c) := by
  constructor
  rw [mix,Measure.finset_sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => div_nonneg (nw j hj) nc.le),
    ← Finset.sum_div,mass,div_self nc.ne',ENNReal.ofReal_one]

theorem mix_support (p : J → Ω) (s : Finset J) (w : J → ℝ) (c : ℝ) [DecidableEq Ω] :
    ∀ᵐ x ∂mix p s w c, x ∈ s.image p := by
  rw [mix,ae_finsetSum_measure_iff]
  intro j hj
  apply Measure.ae_smul_measure
  rw [ae_dirac_eq]
  exact Finset.mem_image_of_mem p hj

theorem mix_int (p : J → Ω) (nc : 0 < c) (nw : ∀ j ∈ s, 0 ≤ w j) (f : Ω → ℝ) :
    (∫ x, f x ∂mix p s w c) = (∑ j ∈ s, w j * f (p j)) / c := by
  rw [mix,integral_finset_sum_measure,Finset.sum_div]
  · refine Finset.sum_congr rfl ?_
    intro j hj
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (div_nonneg (nw j hj) nc.le),
      smul_eq_mul,div_mul_eq_mul_div]
  intro j _
  exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

end Graviterra.TensorDetection.Law

#print axioms Graviterra.TensorDetection.Law.mix_prob
#print axioms Graviterra.TensorDetection.Law.mix_support
#print axioms Graviterra.TensorDetection.Law.mix_int
