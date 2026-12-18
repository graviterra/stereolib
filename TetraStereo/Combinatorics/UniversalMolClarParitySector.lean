import TetraStereo.Combinatorics.UniversalMolClarParityExceptional
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Passing a proper analytic exceptional set to directions -/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter MeasureTheory MeasureTheory.Measure
open scoped Classical Topology ContDiff Pointwise
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def sector (g : V → ℝ) : Set (sphere (0 : V) 1) :=
  {x | ∃ t : ℝ, 0 < t ∧ g (t • x.val) ≠ 0}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem sector_open {g : V → ℝ} (c : Continuous g) : IsOpen (sector g) := by
  have e : sector g =
      ⋃ (t : ℝ) (_ : 0 < t), {x : sphere (0 : V) 1 | g (t • x.val) ≠ 0} := by
    ext x
    simp [sector]
  rw [e]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_ne_fun (c.comp (continuous_const.smul continuous_subtype_val)) continuous_const

theorem sector_full (μ : Measure V) [μ.IsAddHaarMeasure] {g : V → ℝ}
    (c : ContDiff ℝ ω g) {x : V} (n : g x ≠ 0) :
    ∀ᵐ y ∂μ.toSphere, y ∈ sector g := by
  have h := analytic_null μ c n
  have m : MeasurableSet {y : sphere (0:V) 1 | y ∉ sector g} :=
    (sector_open c.continuous).measurableSet.compl
  rw [ae_iff] at h ⊢
  rw [toSphere_apply' μ m,measure_mono_null _ h,mul_zero]
  rintro _ ⟨t,ht,_,⟨v,k,rfl⟩,rfl⟩ ok
  exact k ⟨t,ht.1,ok⟩

assert_kernel_only sector_full
end
end TetraStereo.Clar.Parity
