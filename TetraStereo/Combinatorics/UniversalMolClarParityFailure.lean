import TetraStereo.Combinatorics.UniversalMolClarParitySector
import TetraStereo.Combinatorics.UniversalMolClarParityOptimal

/-! # Generic failure of every fixed undersized panel

All successful states for such a panel are confined to a closed
spherical null set. The same open set works for every Haar
normalization.
-/
namespace TetraStereo.Clar.Matching
open Finset Metric Filter MeasureTheory Frame Comparison Parity
open scoped Classical Topology ContDiff ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {A : Finset (Bits I)}

theorem intensity_analytic (E : I → I → Prop) (z : Bits I) :
    ContDiff ℝ ω (intensity E z).read := by
  have a : ContDiff ℝ ω Complex.re := Complex.reCLM.contDiff
  have b : ContDiff ℝ ω Complex.im := Complex.imCLM.contDiff
  have c : ContDiff ℝ ω Complex.normSq := (a.mul a).add (b.mul b)
  have d : ContDiff ℝ ω (signal E) := ((signal E).restrictScalars ℝ).toContinuousLinearMap.contDiff
  exact c.comp ((contDiff_apply ℝ ℂ z).comp d)

theorem power_analytic (E : I → I → Prop) : ContDiff ℝ ω (powerRead E).read :=
  ContDiff.sum (s := univ) (f := fun z => (intensity E z).read) fun z _ => intensity_analytic E z

def Ambiguous (A : Finset (Bits I)) (x : UnitState E) :=
  ∃ y : UnitState E, Observed A x y ∧ ¬Aligned (amp x) (amp y)

theorem ambiguous_iff (x : UnitState E) : Ambiguous A x ↔ ¬ UniqueState A x := by
  simp [Ambiguous,UniqueState]

theorem failure_open (c : Chart E) (few : A.card < required (Fintype.card (Drawing E))) :
    ∃ U : Set (UnitState E), IsOpen U ∧
      (∀ μ : Measure (carrier E), ∀ [μ.IsAddHaarMeasure], ∀ᵐ x ∂μ.toSphere, x ∈ U) ∧
      ∀ x ∈ U, Ambiguous A x := by
  have a : ∀ i, ContDiff ℝ ω (panelRead E A i).read := fun i => intensity_analytic _ i.val
  obtain ⟨g,s,⟨z,n⟩,k⟩ := exceptional_zero (powerRead_pos c) (power_analytic E) a
    (by simpa only [Fintype.card_coe] using few)
  have h : ContDiff ℝ ω (g ∘ coordinates c) := s.comp (coordinates c).contDiff
  have p : (g ∘ coordinates c) ((coordinates c).symm z) ≠ 0 := by simpa
  refine ⟨_,sector_open h.continuous,fun μ _ => sector_full μ h p,?_⟩
  rintro x ⟨t,ht,v⟩
  apply (ambiguous_iff x).mpr
  intro u
  have d := (determined_iff c A x).mpr u
  apply v
  rw [Function.comp_apply,map_smul,←Complex.coe_smul]
  exact k _ (d.smul (Complex.ofReal_ne_zero.mpr ht.ne'))

theorem failure (c : Chart E) (few : A.card < required (Fintype.card (Drawing E)))
    (μ : Measure (carrier E)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ.toSphere, Ambiguous A x := by
  obtain ⟨_,_,h,k⟩ := failure_open c few
  exact (h μ).mono k

assert_kernel_only failure_open
assert_kernel_only failure
end
end TetraStereo.Clar.Matching
