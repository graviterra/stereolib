import TetraStereo.Engine.RingRotorSplitCapturePoisson
import TetraStereo.Engine.RingRotorSplitArcMarginal

/-! # Integrating the conditional binomial mass over the switch count -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical Vary.Anchor Spectral

theorem retain_one (j : ℕ) (p : Packet) :
    (∑' k, matchSize (k+j) p * binProb j p) = binProb j p := by
  by_cases h : j ≤ p.1
  · rw [tsum_eq_single (p.1 - j)]
    · simp [matchSize,Nat.sub_add_cancel h]
    · intro k hk
      have he : p.1 ≠ k+j := by omega
      simp [matchSize,he]
  · simp [binProb,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

variable {Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {b d : ℝ}

theorem Process.retained_mass (H : Process ν ℱ B) (hb : 0 < b) (hd : b < d) (j : ℕ) :
    (∫ ω, binProb j (marks (track B ω) b d) ∂ν) = Switch.mass (log (d/b)/2) j := by
  let p := fun ω => marks (track B ω) b d
  let F := fun (k : ℕ) ω => matchSize (k+j) (p ω) * binProb j (p ω)
  have hm : AEMeasurable p ν := H.marks_meas hd.le (H.strict_tables hb hd)
  have hF (k : ℕ) (ω : Ω') : F k ω ∈ Icc (0:ℝ) 1 := by
    have hi : binProb j (p ω) ∈ Icc (0:ℝ) 1 := by
      unfold binProb
      rw [← Arc.count_prob]
      exact ⟨measureReal_nonneg,measureReal_le_one⟩
    by_cases he : (p ω).1 = k+j
    · simpa only [F, matchSize, BoundedContinuousFunction.coe_mk,ContinuousMap.coe_mk,
        if_pos he, one_mul] using hi
    · simp [F,matchSize,he]
  have hi (k : ℕ) : Integrable (F k) ν := by
    have h : AEMeasurable (F k) ν :=
      ((matchSize (k+j)).continuous.measurable.comp_aemeasurable hm).mul
        ((binProb_meas j).comp_aemeasurable hm)
    exact Integrable.of_bound h.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [norm_of_nonneg (hF k ω).1]; exact (hF k ω).2)
  have he (k : ℕ) : (∫ ω, F k ω ∂ν) =
      Switch.mass (log (d/b)/2) j * Switch.mass (log (d/b)/2) k :=
    H.split_expectation hb hd j k
  have hs : Summable (fun k => ∫ ω, ‖F k ω‖ ∂ν) := by
    simp_rw [show ∀ k ω, ‖F k ω‖ = F k ω from fun k ω => norm_of_nonneg (hF k ω).1,he]
    exact (Arc.total_mass _).summable.mul_left _
  have h := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [he, show ∀ ω, (∑' k, F k ω) = binProb j (p ω) from fun ω => retain_one j (p ω)] at h
  rw [tsum_mul_left,(Arc.total_mass _).tsum_eq,mul_one] at h
  exact h.symm

assert_kernel_only retain_one
assert_kernel_only Process.retained_mass
end TetraStereo.Engine.RingSaddle.Wiener
