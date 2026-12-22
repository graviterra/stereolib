import TetraStereo.Engine.RingRotorSplitBiasNewWindow
import TetraStereo.Engine.RingRotorSplitSwitchHistory

/-!
# The drifted path law through a first range attainment

No independent stopping-time theorem for the drifted walk is needed.
On arrival by time t the fixed-horizon density can be sampled at first
arrival. Its stopped mean is already one, hence exhaustion over t also
proves arrival with probability one under every drift.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath
variable [IsProbabilityMeasure μ] {c : ℝ}

theorem Process.drift_reached (P : Process μ ℱ B) (hc : 0 ≤ c) (ht : 0 ≤ t)
    {A : Set BrownianPath} (hA : Known BrownianPath.observed (time atTime c) (arrived atTime c) A)
    (k : ℝ) :
    let E := reached (time atTime c) (arrived atTime c) t ∩ A
    P.law k E = stoppedTilt atTime k c (P.law 0) E := by
  intro E
  have Q := P.canonical
  have h := Q.range_stop c
  have hb := Q.weight_fair k
  let τ := cap (time atTime c) (arrived atTime c) t
  have hlim (ω : BrownianPath) : τ ω ≤ t := (h.cap_mem ht ω).2
  have hk : Known BrownianPath.observed τ univ E :=
    hA.at_cap h (Q.range_before le_rfl) ht
  have hR : ∀ᵐ ω ∂P.law 0, |weight atTime k (τ ω) ω| < exp (|k| * c) + 1 :=
    Eventually.of_forall fun ω => lt_add_of_le_of_pos
      (weight_le k (h.cap_mem ht ω).1 (Q.range_bound hc ht ω)) one_pos
  have hs := hb.bounded (h.truncated ht) hk ht hlim (by positivity) hR
  rw [P.drift_time ht (hA t ht), Q.tilt_apply hc, ← hs]
  exact congrArg ENNReal.ofReal (setIntegral_congr_fun
    (BrownianPath.observed.le _ _ (hA t ht)) (fun ω hω => by simp [cap,hω.1,terminal]))

theorem Process.drift_arrived (P : Process μ ℱ B) (hc : 0 ≤ c)
    {A : Set BrownianPath} (hA : Known BrownianPath.observed (time atTime c) (arrived atTime c) A)
    (k : ℝ) :
    P.law k (arrived atTime c ∩ A) =
      stoppedTilt atTime k c (P.law 0) (arrived atTime c ∩ A) := by
  let E := fun n : ℕ => reached (time atTime c) (arrived atTime c) n ∩ A
  have he : arrived atTime c ∩ A = ⋃ n, E n := by
    ext ω
    rw [mem_iUnion]
    exact ⟨fun h => ⟨⌈time atTime c ω⌉₊,⟨h.1,Nat.le_ceil (time atTime c ω)⟩,h.2⟩,
      fun ⟨_,h⟩ => ⟨h.1.1,h.2⟩⟩
  have hm : Monotone E := fun _ _ h _ hw => ⟨reached_mono (Nat.cast_le.mpr h) hw.1,hw.2⟩
  rw [he,hm.measure_iUnion,hm.measure_iUnion]
  exact iSup_congr fun n => P.drift_reached hc (Nat.cast_nonneg n) hA k

theorem Process.drift_tilt_arrives (P : Process μ ℱ B) (hc : 0 ≤ c) (k : ℝ) :
    ∀ᵐ ω ∂stoppedTilt atTime k c (P.law 0), ω ∈ arrived atTime c :=
  (withDensity_absolutelyContinuous _ _).ae_le (P.canonical.arrival hc)

theorem Process.drift_arrives (P : Process μ ℱ B) (hc : 0 ≤ c) (k : ℝ) :
    ∀ᵐ ω ∂P.law k, ω ∈ arrived atTime c := by
  have h := P.canonical.range_stop c
  letI := P.canonical.tilt_probability hc k
  have he := P.drift_arrived hc h.known_univ k
  rw [inter_univ] at he
  exact (mem_ae_iff_prob_eq_one h.meas_done).mpr (he.trans
    ((mem_ae_iff_prob_eq_one h.meas_done).mp (P.drift_tilt_arrives hc k)))

/-- Equality on the entire stopped history, including all Borel tests on
the observed path. Neither side sees the remaining path after the stop. -/
theorem Process.drift_stopped (P : Process μ ℱ B) (hc : 0 ≤ c)
    {A : Set BrownianPath} (hA : MeasurableSet[P.canonical.history c] A) (k : ℝ) :
    P.law k A = stoppedTilt atTime k c (P.law 0) A := by
  trans P.law k (arrived atTime c ∩ A)
  · apply measure_congr
    filter_upwards [P.drift_arrives hc k] with ω hw
    exact propext ⟨fun a => ⟨hw,a⟩,fun a => a.2⟩
  rw [P.drift_arrived hc hA.2]
  apply measure_congr
  filter_upwards [P.drift_tilt_arrives hc k] with ω hw
  exact propext ⟨fun a => a.2,fun a => ⟨hw,a⟩⟩

theorem Process.drift_integral (P : Process μ ℱ B) (hc : 0 ≤ c)
    {g : BrownianPath → ℝ} (hg : Measurable[P.canonical.history c] g) (k : ℝ) :
    (∫ ω, g ω ∂P.law k) = ∫ ω, g ω ∂stoppedTilt atTime k c (P.law 0) := by
  have h := hg.mono (P.canonical.history_sub _) le_rfl
  have he : (P.law k).map g = (stoppedTilt atTime k c (P.law 0)).map g := by
    ext S hS
    rw [Measure.map_apply h hS,Measure.map_apply h hS,P.drift_stopped hc (hg hS)]
  have hh := congrArg (fun ν : Measure ℝ => ∫ y, y ∂ν) he
  dsimp only at hh
  rw [integral_map h.aemeasurable (by fun_prop),integral_map h.aemeasurable (by fun_prop)] at hh
  exact hh

assert_kernel_only Process.drift_arrives
assert_kernel_only Process.drift_stopped
assert_kernel_only Process.drift_integral
end TetraStereo.Engine.RingSaddle.Wiener
