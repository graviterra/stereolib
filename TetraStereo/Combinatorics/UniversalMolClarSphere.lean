import TetraStereo.Combinatorics.UniversalMolClarNull
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Passing to the physical unit sphere

The coefficient coordinates need not respect the norm.
A real linear equivalence gives a change of Haar measure and
the failure set is conical, so its spherical measure is zero.
-/
namespace TetraStereo.Clar.Comparison
open Finset MeasureTheory MeasureTheory.Measure Metric
open scoped Classical Pointwise
noncomputable section
variable {D : Type*} [Fintype D] {T : Finset (D × D)} {r : D}
variable {Ω : Type*} [Fintype Ω] (Q : Rows D Ω)

theorem measurable_regular (T : Finset (D × D)) : MeasurableSet {a | Regular Q T a} := by
  simp only [Regular,Full,Set.setOf_and,Set.setOf_forall]
  exact (MeasurableSet.iInter fun i =>
    (isOpen_ne_fun (continuous_apply i) continuous_const).measurableSet).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => (measurable_bad Q T i j).compl)

theorem Regular.descend {a : D → ℂ} {u : ℂ} (ne : u ≠ 0) (h : Regular Q T (u • a)) :
    Regular Q T a := by
  refine ⟨fun i e => h.1 i (by simp [e]),?_⟩
  rintro i j ⟨b,p,m,d⟩
  apply h.2 i j
  refine ⟨u • b,⟨fun k => ?_,fun e he => ?_⟩,?_,?_⟩
  · simp [p.1]
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_add,map_mul,p.2 e he]
  · rw [homogeneous,homogeneous,m]
  · simp only [together,Pi.smul_apply,smul_eq_mul,← mul_add,map_mul]
    exact fun e => d (mul_left_cancel₀ (Complex.normSq_pos.mpr ne).ne' e)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem regular_sphere (μ : Measure V) [μ.IsAddHaarMeasure]
    (e : V ≃L[ℝ] (D → ℂ)) (g : Reaches T r univ) :
    ∀ᵐ v ∂μ.toSphere, Regular Q T (e v.val) := by
  have h : ∀ᵐ v ∂μ, Regular Q T (e v) :=
    ae_of_ae_map e.continuous.measurable.aemeasurable (regular_ae Q (μ.map e) g)
  have m : MeasurableSet {v : sphere (0:V) 1 | ¬Regular Q T (e v.val)} :=
    ((measurable_regular Q T).preimage (e.continuous.comp continuous_subtype_val).measurable).compl
  rw [ae_iff] at h ⊢
  rw [toSphere_apply' μ m,measure_mono_null _ h,mul_zero]
  rintro _ ⟨t,ht,_,⟨v,n,rfl⟩,rfl⟩ ok
  rw [map_smul,← Complex.coe_smul] at ok
  exact n (Regular.descend Q (Complex.ofReal_ne_zero.mpr ht.1.ne') ok)

assert_kernel_only regular_sphere
end
end TetraStereo.Clar.Comparison
