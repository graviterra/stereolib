import TetraStereo.Engine.RingRotorSplitBiasNewLExit

/-! # The joint law of the next exit direction and duration -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

abbrev Outcome := Bool × ℕ

def rightMass (j n : ℕ) := mass (j+2) (rightExit (j+2)) 1 n
def stayMass (j n : ℕ) := mass (j+2) anyExit 1 n - rightMass j n

theorem right_pos (j n : ℕ) : 0 ≤ rightMass j n :=
  mass_nonnegative (fun i => (right_payoff _ i).1) _ _ _

theorem stay_pos (j n : ℕ) : 0 ≤ stayMass j n := by
  have hr (k i : ℕ) (w : Fin k → Bool) :
      read (j+2) (rightExit (j+2)) k i w ≤ read (j+2) anyExit k i w := by
    induction k generalizing i with
    | zero =>
      rw [read,read]
      split
      · exact (right_payoff _ i).2
      exact le_rfl
    | succ k ih =>
      rw [read,read]
      split
      · exact ih _ _
      exact le_rfl
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => hr n 1 i) (by positivity))

def stepLaw (j : ℕ) : Measure Outcome :=
  Measure.sum fun n : ℕ =>
    ENNReal.ofReal (rightMass j n) • Measure.dirac (true,n) +
    ENNReal.ofReal (stayMass j n) • Measure.dirac (false,n)

instance stepLaw_prob (j : ℕ) : IsProbabilityMeasure (stepLaw j) where
  measure_univ := by
    have hi : 1 ≤ j+2 := by omega
    have h := summable_moment any_payoff hi (by decide : 0 ≤ 2)
    have he := total (by omega) hi
    simp only [moment,pow_zero,one_mul] at h he
    simp only [stepLaw,Measure.sum_apply _ MeasurableSet.univ,Measure.add_apply,
      Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one,
      ← ENNReal.ofReal_add (right_pos _ _) (stay_pos _ _)]
    simp only [stayMass,add_sub_cancel]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mass_nonnegative
      (fun i => (any_payoff i).1) _ _ _) h,he,ENNReal.ofReal_one]

def weighted (j : ℕ) (f : Outcome → ℝ) (n : ℕ) :=
  f (true,n)*rightMass j n + f (false,n)*stayMass j n

theorem step_integral (j : ℕ) {f : Outcome → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : Summable (weighted j f)) :
    Integrable f (stepLaw j) ∧ (∫ z, f z ∂stepLaw j) = ∑' n, weighted j f n := by
  have hm : Measurable f := measurable_of_countable f
  have hp (n) : 0 ≤ weighted j f n := add_nonneg (mul_nonneg (hf _) (right_pos _ _))
    (mul_nonneg (hf _) (stay_pos _ _))
  have he := ENNReal.ofReal_tsum_of_nonneg hp hs
  have hI : Integrable f (stepLaw j) := by
    refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hf)).mpr ?_⟩
    unfold stepLaw
    rw [lintegral_sum_measure]
    simp only [lintegral_add_measure,lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
    refine lt_of_eq_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' n, weighted j f n))
    rw [he]
    apply tsum_congr
    intro n
    rw [weighted,ENNReal.ofReal_add (mul_nonneg (hf _) (right_pos _ _))
      (mul_nonneg (hf _) (stay_pos _ _)),ENNReal.ofReal_mul (hf _), ENNReal.ofReal_mul (hf _)]
    ring
  refine ⟨hI,?_⟩
  rw [stepLaw,integral_sum_measure hI]
  apply tsum_congr
  intro n
  have hi : Integrable f (ENNReal.ofReal (rightMass j n) • Measure.dirac (true,n)) :=
    (integrable_dirac (by simp) : Integrable f (Measure.dirac (true,n))).smul_measure ENNReal.ofReal_ne_top
  have hk : Integrable f (ENNReal.ofReal (stayMass j n) • Measure.dirac (false,n)) :=
    (integrable_dirac (by simp) : Integrable f (Measure.dirac (false,n))).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hi hk,integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal (right_pos _ _),
    ENNReal.toReal_ofReal (stay_pos _ _),smul_eq_mul,smul_eq_mul,weighted]
  ring

assert_kernel_only step_integral
end TetraStereo.Engine.RingSaddle.Lattice.Walk
