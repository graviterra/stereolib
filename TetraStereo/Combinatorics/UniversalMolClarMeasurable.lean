import TetraStereo.Combinatorics.UniversalMolClarExceptions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-! # Measurability of the competing-vector test

Multiplying the discrepancy by an extra real variable eliminates
the strict inequality. The witness set is then closed in a space
exhausted by compact sets. Its projection is a countable union of
compact sets, which makes the Fubini step applicable.
-/
namespace TetraStereo.Clar.Comparison
open Finset MeasureTheory
open scoped Classical
noncomputable section

theorem projected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SigmaCompactSpace X] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set X} (h : IsClosed S) {f : X → Y} (g : Continuous f) :
    MeasurableSet (f '' S) := by
  have u := isSigmaCompact_univ.of_isClosed_subset h (Set.subset_univ S)
  obtain ⟨K,c,e⟩ := u.image g
  rw [← e]
  exact MeasurableSet.iUnion fun i => (c i).isClosed.measurableSet

variable {D : Type*} [Fintype D]
variable {Ω : Type*} [Fintype Ω] (Q : Rows D Ω)

abbrev Test (D : Type*) := (D → ℂ) × (D → ℂ) × ℝ

def locus (T : Finset (D × D)) (i j : D) : Set (Test D) :=
  {x | Data T x.1 x.2.1 ∧ total Q x.1 = total Q x.2.1 ∧
    (together i j x.1 - together i j x.2.1) * x.2.2 = 1}

theorem closed_locus (T : Finset (D × D)) (i j : D) : IsClosed (locus Q T i j) := by
  simp only [locus,Data,total,keep,← sum_filter,together,Set.setOf_and,Set.setOf_forall]
  refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun k => ?_)
    (isClosed_iInter fun e => isClosed_iInter fun _ => ?_)) (IsClosed.inter ?_ ?_)
  all_goals apply isClosed_eq <;> fun_prop

theorem measurable_bad (T : Finset (D × D)) (i j : D) :
    MeasurableSet {a | Bad Q T i j a} := by
  have eq : {a | Bad Q T i j a} = Prod.fst '' locus Q T i j := by
    ext a
    constructor
    · rintro ⟨b,h,k,n⟩
      exact ⟨⟨a,b,(together i j a - together i j b)⁻¹⟩,
        ⟨h,k,mul_inv_cancel₀ (sub_ne_zero.mpr n)⟩,rfl⟩
    · rintro ⟨⟨a,b,t⟩,⟨h,k,d⟩,rfl⟩
      refine ⟨b,h,k,fun eq => ?_⟩
      change (together i j a - together i j b) * t = 1 at d
      simp [eq] at d
  rw [eq]
  exact projected (closed_locus Q T i j) continuous_fst

omit [Fintype D] in
theorem continuous_stretch (i j : D) :
    Continuous (fun x : (D → ℂ) × ℝ => stretch i j x.2 x.1) := by
  apply continuous_pi
  intro k
  simp only [stretch,scale,weight]
  split <;> fun_prop

assert_kernel_only measurable_bad
assert_kernel_only continuous_stretch
end
end TetraStereo.Clar.Comparison
