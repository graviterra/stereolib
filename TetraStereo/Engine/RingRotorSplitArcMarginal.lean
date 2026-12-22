import TetraStereo.Engine.RingRotorSplitArcThin
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Marginal Poisson law for retained limiting switches -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc
open Real MeasureTheory ProbabilityTheory Set Filter Launch Wiener
open scoped Function

theorem total_mass (r : ℝ) : HasSum (Switch.mass r) 1 := by
  apply (hasSum_mul_left_iff (exp_ne_zero r)).mp
  have he : (fun i => exp r * Switch.mass r i) = fun i => r^i / i.factorial := by
    ext n
    rw [Switch.mass, ← mul_div_assoc, ← mul_assoc, Real.exp_neg, mul_inv_cancel₀ (exp_ne_zero r),
      one_mul]
  rw [he, mul_one, Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

lemma number_le (n : ℕ) (w : ℕ → ℝ) : number n w ≤ n := by
  simpa using (Finset.card_le_univ (flips (sample n w)))

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ mΩ} {B : ℝ → Ω → ℝ} {c d : ℝ}

theorem thinned (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d)
    (E : Set Ω) (hE : MeasurableSet[P.history c] E) (k : ℕ) :
    (μ.prod noiseLaw).real {q | q.1 ∈ E ∧ number (turnsSeen B c d q.1) q.2 = k} =
      μ.real E * Switch.mass (log (d/c)/2) k := by
  let N := turnsSeen B c d
  let U := fun m : ℕ => {q : Ω × (ℕ → ℝ) | q.1 ∈ E ∧ N q.1 = m+k ∧ number (N q.1) q.2 = k}
  have hun : {q : Ω × (ℕ → ℝ) | q.1 ∈ E ∧ number (N q.1) q.2 = k} = ⋃ m, U m := by
    ext q
    simp only [U,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨he,h⟩
      have hl := number_le (N q.1) q.2
      rw [h] at hl
      exact ⟨N q.1-k, he, (Nat.sub_add_cancel hl).symm, h⟩
    · rintro ⟨_,he,_,h⟩
      exact ⟨he,h⟩
  have hn : Measurable N := (P.sign_chain.count_meas hc hd).mono (P.history_sub d) le_rfl
  have hu (m : ℕ) : MeasurableSet (U m) := by
    have eq : U m = (E ∩ {ω | N ω = m+k}) ×ˢ {w | number (m+k) w = k} := by
      ext q
      simp only [U,mem_setOf_eq,mem_prod,mem_inter_iff]
      grind
    rw [eq]
    exact ((P.history_sub c E hE).inter (measurableSet_eq_fun hn measurable_const)).prod
      ((measurable_sample (m+k)) (count_meas (m+k) k))
  have hdis : Pairwise (Disjoint on U) := by
    intro i j h
    exact Set.disjoint_left.mpr fun q hi hj => h (Nat.add_right_cancel (hi.2.1.symm.trans hj.2.1))
  have he (m : ℕ) : (μ.prod noiseLaw).real (U m) =
      μ.real E * (Switch.mass (log (d/c)/2) k * Switch.mass (log (d/c)/2) m) :=
    split P hc hd E hE k m
  change (μ.prod noiseLaw).real {q | q.1 ∈ E ∧ number (N q.1) q.2 = k} = _
  rw [hun, measureReal_def, measure_iUnion hdis hu,
    ENNReal.tsum_toReal_eq (fun i => measure_ne_top (μ.prod noiseLaw) (U i))]
  simp only [← measureReal_def, he]
  rw [tsum_mul_left, tsum_mul_left, (total_mass _).tsum_eq, mul_one]

/-- A direct version using the pathwise half-open turn set, and actual
opposite signs in the independent normal sample. The measurable version
is the event in 'thinned'. -/
theorem retained_turns (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d)
    (E : Set Ω) (hE : MeasurableSet[P.history c] E) (k : ℕ) :
    (μ.prod noiseLaw).real {q | q.1 ∈ E ∧
      (Finset.univ.filter fun i : Fin (Extrema.turns (Wiener.track B q.1) c d).ncard =>
        q.2 i.val * q.2 (i.val+1) < 0).card = k} =
      μ.real E * Switch.mass (log (d/c)/2) k := by
  refine (measureReal_congr ?_).trans (thinned P hc hd E hE k)
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := noiseLaw)).ae P.actual
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := noiseLaw)).ae
    (ae_all_iff.mpr effective)
  filter_upwards [h₁,h₂] with q h₁ h₂
  change (q.1 ∈ E ∧ _) = (q.1 ∈ E ∧ number (turnsSeen B c d q.1) q.2 = k)
  rw [h₁ c d hc hd, h₂]

assert_kernel_only retained_turns
assert_kernel_only thinned
end TetraStereo.Engine.RingSaddle.Spectral.Arc
