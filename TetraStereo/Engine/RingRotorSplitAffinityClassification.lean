import TetraStereo.Engine.RingRotorSplitPowerShifts
import TetraStereo.Engine.RingRotorSplitAffinityDichotomy

/-! # Pairwise classification under a uniform Hellinger comparison -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Affinity

variable {X : Type*} [MeasurableSpace X]
variable {p q : ℕ → Measure X} {u : ℕ → X → ℝ}
    [∀ i, IsProbabilityMeasure (p i)] [∀ i, IsProbabilityMeasure (q i)]

open Power

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : ℝ} {s : ℕ → ℝ}
    {m : ℕ → Measure X} {f g : ℕ → X → ℝ}

/-- No stationarity, continuity, or pairwise testing argument is needed after
the two-sided density estimate. The comparison constants may depend on the pair. -/
theorem classification (a : ∀ i, Density (m i) (p i) (f i))
    (d : ∀ i, Density (m i) (q i) (g i))
    (b : ℕ → E →ₗ[ℝ] ℝ) (hs : ∀ i, 0 ≤ s i) (hk : 0 ≤ κ) (hu : κ ≤ 2)
    (v w : E) {c C : ℝ} (hc : 0 < c)
    (H : ∀ i, c * cost κ (s i) (b i v - b i w) ≤ 1 - overlap (m i) (f i) (g i) ∧
      1 - overlap (m i) (f i) (g i) ≤ C * cost κ (s i) (b i v - b i w)) :
    (v-w ∈ shifts b hs hk hu → Measure.infinitePi p ≪ Measure.infinitePi q ∧
      Measure.infinitePi q ≪ Measure.infinitePi p) ∧
    (v-w ∉ shifts b hs hk hu → Measure.infinitePi p ⟂ₘ Measure.infinitePi q) := by
  have ht := dichotomy a d
  let k := fun i => cost κ (s i) (b i (v-w))
  have hk' (i) : 0 ≤ k i := cost_nonneg (hs i) _ _
  have he (i) : c * k i ≤ 1 - overlap (m i) (f i) (g i) ∧
      1 - overlap (m i) (f i) (g i) ≤ C * k i := by
    simpa only [k,map_sub] using H i
  constructor
  · intro h
    change Summable k at h
    exact ht.1 (Summable.of_nonneg_of_le
      (fun i => (mul_nonneg hc.le (hk' i)).trans (he i).1)
      (fun i => (he i).2) (h.mul_left C))
  · intro h
    apply ht.2
    intro hl
    apply h
    exact Summable.of_nonneg_of_le hk' (fun i => (le_div_iff₀' hc).mpr (he i).1)
      (hl.div_const c)

assert_kernel_only classification
end TetraStereo.Engine.RingSaddle.Affinity
