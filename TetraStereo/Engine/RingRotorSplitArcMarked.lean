import TetraStereo.Engine.RingRotorSplitArcProcess

/-! # Half-intensity thinning on actual turns, with globally shared normal labels -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc
open Wiener Launch Launch.FiniteShift

lemma correct_labels :
    ∀ᵐ z ∂noiseLaw, ∀ p n : ℕ, ones (label p n z) =
      Finset.univ.filter fun j : Fin n => z (p+j.val)*z (p+j.val+1) < 0 := by
  have h (i : ℕ) : ∀ᵐ z ∂noiseLaw, z i ≠ 0 := by
    haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
    have hz : ∀ᵐ x ∂noiseLaw.map (fun z => z i), x ≠ 0 := by
      rw [noiseLaw,Measure.infinitePi_map_eval,ae_iff]
      simp
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hz
  filter_upwards [ae_all_iff.mpr h] with z hz p n
  ext j
  have hx := hz (p+j.val)
  have hy := hz (p+j.val+1)
  simp only [ones,Finset.mem_filter,Finset.mem_univ,true_and,label,decide_eq_true_eq,
    sign,mul_neg_iff]
  rcases hx.lt_or_gt with ha|ha <;> rcases hy.lt_or_gt with hb|hb <;>
    simp [*] <;> grind

def adjacentCount (n : ℕ → ℕ) (z : ℕ → ℝ) (i : ℕ) :=
  let p := lengthBefore n i
  (Finset.univ.filter fun j : Fin (n i) => z (p+j.val)*z (p+j.val+1) < 0).card

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ mΩ} {B : ℝ → Ω → ℝ} {c : ℕ → ℝ} {E : Set Ω}

def actualCounts (B : ℝ → Ω → ℝ) (c : ℕ → ℝ) (w : Ω) (i : ℕ) :=
  (Extrema.turns (Wiener.track B w) (c i) (c (i+1))).ncard

/-- On each half-open interval require exactly k kept turns and m discarded turns.
The last normal in a block is also the first normal of the next block. -/
theorem thinning (P : Process μ ℱ B) (hp : 0 < c 0) (hc : StrictMono c)
    (he : MeasurableSet[P.history (c 0)] E) (k m : ℕ → ℕ) (l : ℕ) :
    (μ.prod noiseLaw).real {q | q.1 ∈ E ∧ ∀ i < l, actualCounts B c q.1 i = m i + k i ∧
      adjacentCount (actualCounts B c q.1) q.2 i = k i} = μ.real E *
      ∏ i ∈ Finset.range l, (Switch.mass (log (c (i+1)/c i)/2) (k i) *
        Switch.mass (log (c (i+1)/c i)/2) (m i)) := by
  refine (measureReal_congr ?_).trans (partition_law P hp hc he k m l)
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := noiseLaw)).ae P.actual
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := noiseLaw)).ae correct_labels
  filter_upwards [h₁,h₂] with q h₁ h₂
  have ha : ∀ i, turnsSeen B (c i) (c (i+1)) q.1 = actualCounts B c q.1 i :=
    fun i => h₁ _ _ (hp.trans_le (hc.monotone (Nat.zero_le i))) (hc (Nat.lt_succ_self _))
  change (q.1 ∈ E ∧ ∀ i < l, actualCounts B c q.1 i = m i + k i ∧
    adjacentCount (actualCounts B c q.1) q.2 i = k i) =
    (q.1 ∈ E ∧ ∀ i < l, turnsSeen B (c i) (c (i+1)) q.1 = m i + k i ∧
    selected c B q.1 q.2 i = k i)
  have hs (i : ℕ) : selected c B q.1 q.2 i = adjacentCount (actualCounts B c q.1) q.2 i := by
    let n := fun j => turnsSeen B (c j) (c (j+1)) q.1
    have hn : n = actualCounts B c q.1 := funext ha
    change (ones (label (lengthBefore n i) (n i) q.2)).card = _
    rw [← hn,h₂]
    rfl
  simp only [hs,ha]

assert_kernel_only thinning
end TetraStereo.Engine.RingSaddle.Spectral.Arc
