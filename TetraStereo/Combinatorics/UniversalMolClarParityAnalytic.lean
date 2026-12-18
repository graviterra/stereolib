import TetraStereo.Combinatorics.UniversalMolClarParityLower
import TetraStereo.Combinatorics.UniversalMolClarNull
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Topology

/-! # A nontrivial real analytic function vanishes on a null set

Restrict to lines through one nonzero value. Their discrete
exceptional sets are null, so a single nonzero dilation gives
a null exceptional section by Fubini.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter MeasureTheory MeasureTheory.Measure
open scoped Classical Topology ComplexConjugate ContDiff Pointwise
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

theorem line_null (c : ContDiff ℝ ω f) (n : f x ≠ 0) (z : E) :
    ∀ᵐ t : ℝ, f (x + t • z) ≠ 0 := by
  have h : ContDiff ℝ ω (fun t : ℝ => f (x + t • z)) :=
    c.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain e|e := h.analyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ
  · exact False.elim (n (by simpa using e (Set.mem_univ (0:ℝ))))
  have a := e.filter_mono (ae_restrict_le_codiscreteWithin (μ := volume) MeasurableSet.univ)
  rwa [Measure.restrict_univ] at a

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem transfer_null (μ : Measure E) [μ.IsAddHaarMeasure] {t : ℝ} (p : t ≠ 0)
    (h : ∀ᵐ z ∂μ, f (x + t • z) ≠ 0) : ∀ᵐ a ∂μ, f a ≠ 0 := by
  rw [ae_iff] at h ⊢
  have e : (fun z => x + z) ⁻¹' {a | ¬ f a ≠ 0} =
      t • {z | ¬ f (x + t • z) ≠ 0} := by
    ext z
    constructor
    · intro k
      exact ⟨t⁻¹ • z,by simpa only [Set.mem_setOf_eq,smul_inv_smul₀ p] using k,smul_inv_smul₀ p z⟩
    · rintro ⟨w,k,rfl⟩
      exact k
  rw [←measure_preimage_add μ x,e,addHaar_smul,h,mul_zero]

theorem analytic_null (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : ContDiff ℝ ω f) (n : f x ≠ 0) : ∀ᵐ a ∂μ, f a ≠ 0 := by
  have op : MeasurableSet {z : E × ℝ | f (x + z.2 • z.1) ≠ 0} :=
    (isOpen_ne_fun (c.continuous.comp
      (continuous_const.add (continuous_snd.smul continuous_fst))) continuous_const).measurableSet
  have good : ∀ᵐ t : ℝ, ∀ᵐ z ∂μ, f (x + t • z) ≠ 0 :=
    (ae_ae_comm (p := fun z t => f (x + t • z) ≠ 0) op).mp
      (Eventually.of_forall (line_null c n))
  obtain ⟨_,p,h⟩ := (((volume : Measure ℝ).ae_ne 0).and good).exists
  exact transfer_null μ p h

assert_kernel_only analytic_null
end
end TetraStereo.Clar.Parity
