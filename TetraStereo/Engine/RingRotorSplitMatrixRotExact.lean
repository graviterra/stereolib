import TetraStereo.Engine.RingRotorSplitMatrixRotSuffix

/-! # Sharp recovery, equivalence and singularity of the exact record -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Joint
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L)


open MeasureTheory ProbabilityTheory Power GaussianBound


structure Gate (μ : Measure (Bath (Fin 2))) (H : S.Planar ρ α σ axis)
    (L : Plane →L[ℝ] ℝ) (p b : ℝ) : Prop where
  correct : p ≤ b → Corrected μ H L p
  restart : ∀ n x y, level H L n x = level H L n y ∨ b < p → suffix S μ n x ≪ suffix S μ n y

def Exact (μ : Measure (Bath (Fin 2))) (S : Model (Fin 2)) (L : Plane →L[ℝ] ℝ) :=
  ∃ T : Record (Fin 2) → ℝ, Measurable T ∧
    ∀ᵐ w ∂μ, ∀ x, T (S.positions x w) = L (S.u x)

variable {μ : Measure (Bath (Fin 2))} {p b : ℝ}

lemma Corrected.exactLevel (h : Corrected μ H L p) : Exact μ S L := by
  obtain ⟨T,hT,he⟩ := h
  refine ⟨T,hT,?_⟩
  filter_upwards [he] with w hw x
  simpa using (hw x (S.positions x w) (by simp)).2

lemma Exact.separate (h : Exact μ S L) {x y : Phase (Fin 2)} (hne : L (S.u x) ≠ L (S.u y)) :
    μ.map (S.positions x) ⟂ₘ μ.map (S.positions y) := by
  obtain ⟨T,hT,he⟩ := h
  let A := T ⁻¹' {L (S.u y)}
  have hA : MeasurableSet A := hT (measurableSet_singleton _)
  refine ⟨A,hA,?_,?_⟩
  · rw [Measure.map_apply (S.measurable_positions x) hA]
    apply measure_mono_null _ (ae_iff.mp he)
    intro w hw h
    exact hne ((h x).symm.trans hw)
  · rw [Measure.map_apply (S.measurable_positions y) hA.compl]
    apply measure_mono_null _ (ae_iff.mp he)
    intro w hw h
    exact hw (h y)

variable (G : Gate μ H L p b)
include G

theorem Gate.transfer (x y : Phase (Fin 2)) (he : L (S.u x) = L (S.u y) ∨ b < p) :
    μ.map (S.positions x) ≪ μ.map (S.positions y) := by
  simpa only [suffix_zero] using G.restart 0 x y (by simpa only [level_zero] using he)

variable [IsProbabilityMeasure μ]

theorem Gate.classify (x y : Phase (Fin 2)) :
    (μ.map (S.positions x) ≪ μ.map (S.positions y) ↔ L (S.u x) = L (S.u y) ∨ b < p) ∧
    (μ.map (S.positions x) ⟂ₘ μ.map (S.positions y) ↔ L (S.u x) ≠ L (S.u y) ∧ p ≤ b) := by
  haveI : IsProbabilityMeasure (μ.map (S.positions x)) :=
    Measure.isProbabilityMeasure_map (S.measurable_positions x).aemeasurable
  have hh := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    (μ := μ.map (S.positions x)) (ν := μ.map (S.positions y))
  have hv := G.transfer x y
  by_cases h : L (S.u x) = L (S.u y) ∨ b < p
  · have ha := hv h
    have hn (hs : μ.map (S.positions x) ⟂ₘ μ.map (S.positions y)) := (NeZero.ne _) (hh ha hs)
    exact ⟨iff_of_true ha h,iff_of_false hn (fun ⟨hne,hp⟩ => h.elim hne (not_lt.mpr hp))⟩
  · have h' : L (S.u x) ≠ L (S.u y) ∧ p ≤ b := by simpa using h
    have ht := (G.correct h'.2).exactLevel.separate h'.1
    exact ⟨iff_of_false (fun ha => (NeZero.ne _) (hh ha ht)) h,iff_of_true ht h'⟩

include J in
theorem sharp : Exact μ S L ↔ p ≤ b := by
  refine ⟨fun he => le_of_not_gt fun hp => ?_,fun hp => (G.correct hp).exactLevel⟩
  have hs : L (S.u S.reference) ≠ L (S.u (S.source a)) := by simp [J.unit]
  exact (not_le.mpr hp) (((G.classify _ _).2.mp (he.separate hs)).2)

assert_kernel_only Gate.classify
assert_kernel_only sharp
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
