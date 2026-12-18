import TetraStereo.Combinatorics.UniversalMolClarParityFailure

/-! # Pointwise generic optimality of the fixed panel

Outside a single closed null set every smaller choice of
outcomes has a rival. A single fixed choice at the threshold
works almost everywhere on a solid patch.
-/
namespace TetraStereo.Clar.Matching
open Finset Metric Filter MeasureTheory Frame Comparison Parity
open scoped Classical Topology
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

theorem all_smaller_open (c : Chart E) :
    ∃ U : Set (UnitState E), IsOpen U ∧ Dense U ∧
      (∀ μ : Measure (carrier E), ∀ [μ.IsAddHaarMeasure], ∀ᵐ x ∂μ.toSphere, x ∈ U) ∧
      ∀ x ∈ U, ∀ A : Finset (Bits I),
        A.card < required (Fintype.card (Drawing E)) → Ambiguous A x := by
  let S := {A : Finset (Bits I) // A.card < required (Fintype.card (Drawing E))}
  choose V op full miss using fun i : S => failure_open c i.property
  let U := ⋂ i, V i
  have u (μ : Measure (carrier E)) [μ.IsAddHaarMeasure] : ∀ᵐ x ∂μ.toSphere, x ∈ U := by
    simp only [U,Set.mem_iInter]
    exact ae_all_iff.mpr fun i => full i μ
  refine ⟨U,isOpen_iInter_of_finite op,Measure.dense_of_ae (u Measure.addHaar),u,?_⟩
  intro x p A h
  exact miss ⟨A,h⟩ x (Set.mem_iInter.mp p _)

def Sharp (E : I → I → Prop) (m : ℕ) :=
  ∃ A : Finset (Bits I), A.card = m ∧
    ∀ μ : Measure (carrier E), ∀ [μ.IsAddHaarMeasure], ∀ᵐ x ∂μ.toSphere,
      UniqueState A x ∧ ∀ B : Finset (Bits I), B.card < m → Ambiguous B x

theorem sharp_generic {B : Finset Point} {c : Chart E} (h : Hex.Solid c B) :
    Sharp E (required (Fintype.card (Drawing E))) := by
  obtain ⟨A,f,g⟩ := (exact_panel h).mpr le_rfl
  have u := necessary_entries c (μ := Measure.addHaar) (A := A) (g _)
  obtain ⟨U,_,_,full,miss⟩ := all_smaller_open c
  refine ⟨A,le_antisymm f u,?_⟩
  intro μ _
  filter_upwards [g μ,full μ] with x k p
  exact ⟨k,miss x p⟩

theorem sharp_numbered {B : Finset Point} {c : Chart E} (h : Hex.Solid c B)
    {k : ℕ} (n : Nat.card (Drawing E) = k) : Sharp E (required k) := by
  rw [Nat.card_eq_fintype_card] at n
  rw [←n]
  exact sharp_generic h

assert_kernel_only all_smaller_open
assert_kernel_only sharp_generic
end
end TetraStereo.Clar.Matching

namespace TetraStereo.Clar
open scoped Classical

theorem Patch28.sharpPanel : Matching.Sharp Patch28.G.edge 67 :=
  Matching.sharp_numbered Patch28.disk (k := 34)
    ((@Nat.card_eq_fintype_card _ _).trans Patch28.drawings)

theorem Patch50.sharpPanel : Matching.Sharp Patch50.G.edge 1359 :=
  Matching.sharp_numbered Patch50.disk (k := 680)
    ((@Nat.card_eq_fintype_card _ _).trans Patch50.drawings)

assert_kernel_only Patch28.sharpPanel
assert_kernel_only Patch50.sharpPanel
end TetraStereo.Clar
