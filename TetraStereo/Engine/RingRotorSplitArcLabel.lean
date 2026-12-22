import TetraStereo.Engine.RingRotorSplitArcMarginal

/-! # Consecutive blocks of sign changes with a shared boundary normal -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc

def label (p n : ℕ) (w : ℕ → ℝ) (i : Fin n) : Bool :=
  decide (sign (w (p+i.val)) ≠ sign (w (p+i.val+1)))

def ones {n : ℕ} (b : Fin n → Bool) := Finset.univ.filter fun i => b i = true

theorem label_prefix (n : ℕ) (w : ℕ → ℝ) : ones (label 0 n w) = flips (sample n w) := by
  ext
  simp [ones,label,flips,changes,bits,sample]

lemma ones_inj (n : ℕ) : Function.Injective (ones (n := n)) := by
  intro a b h
  ext i
  have he : i ∈ ones a ↔ i ∈ ones b := by rw [h]
  simpa [ones] using he

lemma label_event {n : ℕ} (a : Fin n → Bool) :
    (label 0 n) ⁻¹' {a} = (sample n) ⁻¹' {w | flips w = ones a} := by
  ext w
  simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq, ← label_prefix, (ones_inj n).eq_iff]

lemma label_meas (n : ℕ) : Measurable (label 0 n) := by
  apply measurable_to_countable'
  intro a
  rw [label_event]
  exact (measurable_sample n) (flips_meas _)

lemma label_mass {n : ℕ} (a : Fin n → Bool) :
    noiseLaw.real (label 0 n ⁻¹' {a}) = (1/2)^n := by
  rw [label_event,← map_measureReal_apply (measurable_sample n) (flips_meas _),
    sample_law, fair_changes]

def splitLabel (p n : ℕ) (w : ℕ → ℝ) := (label 0 p w,label p n w)

lemma split_meas (p n : ℕ) : Measurable (splitLabel p n) := by
  let h := fun a : Fin (p+n) → Bool =>
    ((fun i : Fin p => a (Fin.castAdd n i)),fun i : Fin n => a (Fin.natAdd p i))
  have he : splitLabel p n = h ∘ label 0 (p+n) := by
    ext <;> simp [splitLabel,label,h]
  rw [he]
  exact (measurable_of_countable h).comp (label_meas _)

lemma split_event {p n : ℕ} (a : Fin p → Bool) (b : Fin n → Bool) :
    splitLabel p n ⁻¹' {(a,b)} = label 0 (p+n) ⁻¹' {Fin.append a b} := by
  ext w
  have he : Fin.append (label 0 p w) (label p n w) = label 0 (p+n) w := by
    convert Fin.append_castAdd_natAdd (f := label 0 (p+n) w) (m := p) (n := n) using 2
    funext i
    simp [label]
  simp only [mem_preimage,mem_singleton_iff,splitLabel,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact he.symm
  · intro h
    rw [← he] at h
    exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd n i),
      funext fun i => by simpa using congrFun h (Fin.natAdd p i)⟩

theorem split_law (p n : ℕ) :
    noiseLaw.map (splitLabel p n) =
    (noiseLaw.map (label 0 p)).prod (noiseLaw.map (label 0 n)) := by
  haveI := Measure.isProbabilityMeasure_map (μ := noiseLaw) (label_meas p).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := noiseLaw) (label_meas n).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := noiseLaw) (split_meas p n).aemeasurable
  apply Measure.ext_of_singleton
  rintro ⟨a,b⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simp only [← measureReal_def]
  rw [map_measureReal_apply (split_meas p n) (measurableSet_singleton _),split_event,label_mass,
    ← Set.singleton_prod_singleton,measureReal_prod_prod,
    map_measureReal_apply (label_meas _) (measurableSet_singleton _),
    map_measureReal_apply (label_meas _) (measurableSet_singleton _),label_mass,label_mass,pow_add]

assert_kernel_only split_law
end TetraStereo.Engine.RingSaddle.Spectral.Arc
