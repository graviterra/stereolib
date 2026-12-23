import TetraStereo.Engine.RingRotorSplitBiasNewLHit

/-! # Exact probability of an exit and any event of its unused suffix -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

instance words_prob (n : ℕ) : IsProbabilityMeasure (words n) := by
  unfold words
  infer_instance

theorem atom_mass (j n : ℕ) (b : Bool) :
    stepLaw j {(b,n)} = ENNReal.ofReal (if b then rightMass j n else stayMass j n) := by
  rw [stepLaw, Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single n]
  · cases b <;> simp
  intro m hm
  simp [hm]

theorem accepted (j n : ℕ) (b : Bool) :
    (words n).real (accepts j (b,n)) = if b then rightMass j n else stayMass j n := by
  classical
  have hm : MeasurableSet (accepts j (b,n)) := (Set.to_countable _).measurableSet
  rw [← integral_indicator_one hm,integral_fintype _ Integrable.of_finite]
  have hw (v : Fin n → Bool) : (words n).real {v} = 1 / 2^n := by
    rw [measureReal_def,word_mass, ENNReal.toReal_ofReal (by positivity)]
  simp only [hw,smul_eq_mul,← Finset.sum_div,one_div,inv_mul_eq_div]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,stayMass,rightMass,mass,← sub_div,
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by
      simp only [Set.indicator,accepts,mem_setOf_eq,Pi.one_apply]
      exact (reads _ _ _ v).2
  simp only [↓reduceIte,rightMass,mass]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by
    simp only [Set.indicator,accepts,mem_setOf_eq,Pi.one_apply]
    exact (reads _ _ _ v).1

theorem fresh (j : ℕ) (k : Outcome) {E : Set Bits} (hE : MeasurableSet E) :
    stream (passage j k ∩ drop k.2 ⁻¹' E) = stepLaw j {k} * stream E := by
  rcases k with ⟨b,n⟩
  have hm : MeasurableSet (accepts j (b,n)) := (Set.to_countable _).measurableSet
  have h := (split_stream n).measure_preimage (hm.prod hE).nullMeasurableSet
  rw [Measure.prod_prod,← ofReal_measureReal (μ := words n),accepted,← atom_mass] at h
  exact h

assert_kernel_only atom_mass
assert_kernel_only accepted
assert_kernel_only fresh
end TetraStereo.Engine.RingSaddle.Lattice.Walk
