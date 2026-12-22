import TetraStereo.Engine.RingRotorSplitLaunchNewFinite
import TetraStereo.Engine.RingRotorSplitPopulation
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Identifying a launch population from the joint law of two positions

Assume the initial damping and the first tail coefficient are nonzero
in each coordinate. The joint law of the first two positions determines
the law of any random launch independent of the bath. No integrability
or density of that launch law is required. This identification result
gives no guarantee of numerical stability.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle
open MeasureTheory ProbabilityTheory GaussianBound Launch.FiniteShift

namespace Launch.FiniteShift

variable {ι : Type} [Fintype ι]

/-- A direct nonvanishing proof using the finite Gaussian score law. -/
theorem nowhere_zero (L : StrongDual ℝ (ι → ℝ)) : charFunDual (standard ι) L ≠ 0 := by
  classical
  let a := fun i => L (Pi.single i 1)
  have he : (L : (ι → ℝ) → ℝ) = score a := by
    funext x
    change L x = ∑ i, a i * x i
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Pi.single i (x i) = x i • (Pi.single i 1 : ι → ℝ) := by
      ext j
      by_cases h : j = i <;> simp [Pi.single_apply, h]
    rw [hi, map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_eq_charFun_map_one, he, score_law, charFun_gaussianReal]
  exact Complex.exp_ne_zero _

/-- Independent standard Gaussian perturbations preserve the ability to
identify an arbitrary finite measure from its law. -/
theorem cancel_standard {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ∗ standard ι = ν ∗ standard ι) : μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  apply mul_right_cancel₀ (nowhere_zero L)
  rw [← charFunDual_conv, ← charFunDual_conv, h]

assert_kernel_only nowhere_zero
assert_kernel_only cancel_standard
end Launch.FiniteShift

namespace Split.Schedule

variable {ι : Type} [Fintype ι] (S : Schedule ι)

/-- Finite innovations relative to the fixed zero reference launch. -/
def signal (N : ℕ) (x : Phase ι) := (channels ι N).restrict (S.shift x 0)

theorem signal_read (N : ℕ) (x : Phase ι) (w : Kicks ι) :
    S.innovations 0 N (frames N (S.positions x w)) = S.signal N x + (channels ι N).restrict w := by
  rw [S.replay x 0, S.innovations_frames]
  rfl

theorem measurable_signal (hm : S.Regular) (N : ℕ) : Measurable (S.signal N) := by
  have he : S.signal N = S.innovations 0 N ∘ frames N ∘ (fun x => S.positions x 0) := by
    funext x
    simp only [Function.comp_apply, S.signal_read]
    ext i
    simp [Finset.restrict]
  rw [he]
  exact (S.measurable_innovations 0 hm N).comp ((measurable_frames N).comp
    ((S.measurable_traces hm).comp (measurable_id.prodMk measurable_const)))

theorem innovation_population (hm : S.Regular) (N : ℕ)
    (π : Measure (Phase ι)) [IsProbabilityMeasure π] :
    ((S.population π).map (frames N)).map (S.innovations 0 N) =
      π.map (S.signal N) ∗ standard (channels ι N) := by
  have hr : (white (ι × ℕ)).map (channels ι N).restrict = standard (channels ι N) :=
    Measure.infinitePi_map_restrict (fun _ : ι × ℕ => Launch.normal)
  rw [population, Measure.map_map (measurable_frames _) (S.measurable_traces hm),
    Measure.map_map (S.measurable_innovations 0 hm _) ((measurable_frames _).comp (S.measurable_traces hm)),
    Measure.conv, ← hr,
    Measure.map_prod_map π (white (ι × ℕ)) (S.measurable_signal hm _) (Finset.measurable_restrict _),
    Measure.map_map (show Measurable (fun z : (channels ι N → ℝ) × (channels ι N → ℝ) => z.1 + z.2) by fun_prop)
      (show Measurable (Prod.map (S.signal N) ((channels ι N).restrict (π := fun _ : ι × ℕ => ℝ))) from
        (S.measurable_signal hm N).prodMap (Finset.measurable_restrict _))]
  exact congrArg (fun f => (π.prod (white (ι × ℕ))).map f)
    (funext fun z => S.signal_read N z.1 z.2)

/-- In addition to a nondegenerate first thermostat, only the first
tail coefficient must be nonzero. Later drift ratios do not occur. -/
theorem signal_two_injective (h₀ : ∀ i, S.decay i 0 ≠ 0)
    (h₁ : ∀ i, S.a 1 / S.b 1 + S.decay i 1 ≠ 0) :
    Function.Injective (S.signal 2) := by
  intro x y he
  have hθ (i : ι) : S.theta x i = S.theta y i := by
    have ht : (i,1) ∈ channels ι 2 := by simp [channels]
    have h : S.shift x 0 (i,1) = S.shift y 0 (i,1) := congrFun he ⟨(i,1),ht⟩
    have hc : S.coefficient i 0 ≠ 0 := by
      simpa [coefficient] using div_ne_zero (h₁ i) (mul_ne_zero (S.hb 0) (S.hn i 1))
    rw [S.shift_later x 0 i 0, S.shift_later y 0 i 0] at h
    exact sub_left_inj.mp (mul_left_cancel₀ (mul_ne_zero (by norm_num) hc) h)
  have hw (i : ι) : S.speed 0 x i = S.speed 0 y i := by
    have ht : (i,0) ∈ channels ι 2 := by simp [channels]
    have h : S.shift x 0 (i,0) = S.shift y 0 (i,0) := congrFun he ⟨(i,0),ht⟩
    rw [shift_initial, shift_initial, sub_left_inj, firstMean, firstMean, hθ i,
      div_left_inj' (S.hn i 0), add_left_inj] at h
    exact mul_left_cancel₀ (h₀ i) h
  have hq : x.1 = y.1 := by
    funext i
    have h := hθ i
    rw [theta, theta, hw i, add_left_inj] at h
    exact h
  refine Prod.ext hq (funext fun i => ?_)
  have h := hw i
  rw [speed, speed, hq, add_left_inj] at h
  exact h

/-- No moments of the population laws and no invertibility assumption
on the position-dependent kicks are required. -/
theorem two_frame_identification (hm : S.Regular) (h₀ : ∀ i, S.decay i 0 ≠ 0)
    (h₁ : ∀ i, S.a 1 / S.b 1 + S.decay i 1 ≠ 0)
    (π ρ : Measure (Phase ι)) [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] :
    (S.population π).map (frames 2) = (S.population ρ).map (frames 2) ↔ π = ρ := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  apply ((S.measurable_signal hm 2).measurableEmbedding (S.signal_two_injective h₀ h₁)).map_injective
  apply cancel_standard
  rw [← S.innovation_population hm 2 π, ← S.innovation_population hm 2 ρ, h]

assert_kernel_only signal_read
assert_kernel_only measurable_signal
assert_kernel_only innovation_population
assert_kernel_only signal_two_injective
assert_kernel_only two_frame_identification

end Split.Schedule
end TetraStereo.Engine.RingSaddle
end
