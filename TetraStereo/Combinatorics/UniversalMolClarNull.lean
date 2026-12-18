import TetraStereo.Combinatorics.UniversalMolClarMeasurable

/-! # Generic recovery by a single total-intensity test

First move two entries together. Almost every real scale detects
every discrepancy on that pair, for each full-support input.
Reverse the quantifiers by Fubini and transfer back by the
invertible linear change of coordinates for one good scale.
-/
namespace TetraStereo.Clar.Comparison
open Finset MeasureTheory MeasureTheory.Measure
open scoped Classical
noncomputable section
variable {D : Type*} [Fintype D] {T : Finset (D × D)} {r : D}
variable {Ω : Type*} [Fintype Ω] (Q : Rows D Ω)
variable (μ : Measure (D → ℂ)) [μ.IsAddHaarMeasure]

theorem full_ae : ∀ᵐ a ∂μ, Full a := by
  unfold Full
  refine ae_all_iff.mpr fun i => ?_
  let M := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : D => ℂ) i)
  have n : M ≠ ⊤ := by
    intro e
    have m : (fun _ => (1:ℂ)) ∈ M := e.symm ▸ Submodule.mem_top
    exact one_ne_zero (show (1:ℂ) = 0 from m)
  rw [ae_iff]
  simpa [M,SetLike.ext'_iff,Set.ext_iff] using addHaar_submodule μ M n

omit [Fintype D] in
def stretch_map (i j : D) (t : ℝ) : (D → ℂ) →ₗ[ℝ] (D → ℂ) where
  toFun := stretch i j t
  map_add' a b := by funext k;simp [stretch,scale,mul_add]
  map_smul' c a := by funext k;simp [stretch,scale,Complex.real_smul,mul_left_comm]

theorem pull_null (i j : D) {t : ℝ} (n : t ≠ 0) {P : (D → ℂ) → Prop}
    (h : ∀ᵐ a ∂μ, P (stretch i j t a)) : ∀ᵐ a ∂μ, P a := by
  rw [ae_iff] at *
  let L := stretch_map i j t
  have eq : {a | ¬ P a} = L '' {a | ¬ P (stretch i j t a)} := by
    ext a
    constructor
    · intro ha
      exact ⟨stretch i j t⁻¹ a,by simpa only [Set.mem_setOf_eq,stretch_cancel i j n] using ha,
        stretch_cancel i j n _⟩
    · rintro ⟨x,hx,rfl⟩
      exact hx
  rw [eq,addHaar_image_linearMap,h,mul_zero]

theorem bad_null (g : Reaches T r univ) (i j : D) : ∀ᵐ a ∂μ, ¬ Bad Q T i j a := by
  have sections : ∀ᵐ a ∂μ, ∀ᵐ t : ℝ, ¬ Bad Q T i j (stretch i j t a) := by
    filter_upwards [full_ae μ] with a f
    obtain ⟨X,_,e⟩ := exceptional Q g f i j
    filter_upwards [(volume : Measure ℝ).ae_ne 0,
      X.finite_toSet.countable.ae_notMem volume] with t n m
    exact fun h => m (e t n h)
  have m : MeasurableSet {x : (D → ℂ) × ℝ | ¬ Bad Q T i j (stretch i j x.2 x.1)} :=
    ((measurable_bad Q T i j).preimage (continuous_stretch i j).measurable).compl
  have good : ∀ᵐ t : ℝ, ∀ᵐ a ∂μ, ¬ Bad Q T i j (stretch i j t a) :=
    (ae_ae_comm (p := fun a t => ¬ Bad Q T i j (stretch i j t a)) m).mp sections
  obtain ⟨_,n,h⟩ := (((volume : Measure ℝ).ae_ne 0).and good).exists
  exact pull_null μ i j n h

def Regular (T : Finset (D × D)) (a : D → ℂ) := Full a ∧ ∀ i j, ¬Bad Q T i j a

theorem regular_ae (g : Reaches T r univ) : ∀ᵐ a ∂μ, Regular Q T a :=
  (full_ae μ).and (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => bad_null Q μ g i j)

theorem regular_align {a b : D → ℂ} (r : D) (h : Regular Q T a)
    (m : Data T a b) (u : total Q a = total Q b) : Aligned a b := by
  exact align (h.1 r) m.1 fun i j => by_contra fun n => h.2 i j ⟨b,m,u,n⟩

assert_kernel_only full_ae
assert_kernel_only regular_ae
assert_kernel_only regular_align
end
end TetraStereo.Clar.Comparison
