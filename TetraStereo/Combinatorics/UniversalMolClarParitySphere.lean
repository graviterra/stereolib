import TetraStereo.Combinatorics.UniversalMolClarParityState

/-! # Almost-everywhere recovery gives dense determination

The Haar-induced sphere measure is positive on nonempty open
subsets. Scale the sphere through an arbitrary nonzero target
coefficient vector and transfer density by the chart.
-/
namespace TetraStereo.Clar.Matching
open Finset Frame Comparison Parity Metric Filter MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {A : Finset (Bits I)}

theorem dense_coefficients (c : Chart E) {μ : Measure (carrier E)} [μ.IsAddHaarMeasure]
    (ae : ∀ᵐ x ∂μ.toSphere, UniqueState A x) (a : Coeff E) (ha : a ≠ 0) :
    ∃ᶠ b in 𝓝 a, Determined (powerRead E) (panelRead E A) b := by
  let v := (coordinates c).symm a
  have p : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa [v] using ha)
  let x : UnitState E := ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ p])⟩
  let g (y : UnitState E) := (‖v‖ : ℂ) • coordinates c y.val
  have cg : Continuous g := continuous_const.smul ((coordinates c).continuous.comp continuous_subtype_val)
  have e : g x = a := by
    have r : (‖v‖ : ℂ) • coordinates c x.val = ‖v‖ • coordinates c x.val := by
      funext i
      simp [Complex.real_smul]
    unfold g
    rw [r,←map_smul,show ‖v‖ • x.val = v from smul_inv_smul₀ p v]
    exact (coordinates c).apply_symm_apply a
  have lim : Tendsto g (𝓝 x) (𝓝 a) := by simpa only [e] using cg.tendsto x
  have often : ∃ᶠ y in 𝓝 x, UniqueState A y :=
    mem_closure_iff_frequently.mp (Measure.dense_of_ae ae x)
  intro fail
  apply often
  filter_upwards [lim.eventually fail] with y k
  intro h
  exact k (((determined_iff c A y).mpr h).smul (Complex.ofReal_ne_zero.mpr p))

theorem necessary_entries (c : Chart E) {μ : Measure (carrier E)} [μ.IsAddHaarMeasure]
    (ae : ∀ᵐ x ∂μ.toSphere, UniqueState A x) :
    required (Fintype.card (Drawing E)) ≤ A.card := by
  simpa only [Fintype.card_coe] using
    readout_lower (powerRead E) (panelRead E A) (powerRead_pos c) (dense_coefficients c ae)

theorem Sufficient.lower {m : ℕ} (ok : Sufficient E m) (c : Chart E) :
    required (Fintype.card (Drawing E)) ≤ m := by
  obtain ⟨A,f,g⟩ := ok
  exact (necessary_entries (A := A) c (μ := Measure.addHaar) (g _)).trans f

assert_kernel_only necessary_entries
assert_kernel_only Sufficient.lower
end
end TetraStereo.Clar.Matching
