import TetraStereo.Combinatorics.UniversalMolClarParitySquare

/-! # Padding a measurement list with zeros -/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {D Ω : Type*} [Fintype D] {r : D} {q : Readout D} {W : Ω → Readout D}
  {A : Space (Axes r) ≃L[ℝ] Space (Axes r)} {y : Space (Axes r)}

def pad (q : Readout D) (W : Ω → Readout D) (e : Ω ↪ Drop (root r)) (i : Axes r) :=
  if i = root r then q else if p : ∃ j, (e j).val = i then W p.choose else silent D

theorem pad_root (q : Readout D) (W : Ω → Readout D) (e : Ω ↪ Drop (root r)) :
    pad q W e (root r) = q := if_pos rfl

theorem pad_read (q : Readout D) (W : Ω → Readout D) (e : Ω ↪ Drop (root r)) (j : Ω) :
    pad q W e (e j).val = W j := by
  have p : ∃ i, (e i).val = (e j).val := ⟨j,rfl⟩
  rw [pad,if_neg (e j).property,dif_pos p,e.injective (Subtype.ext p.choose_spec)]

theorem pad_aligned (e : Ω ↪ Drop (root r)) (h : Determined q W (emit r y))
    (z : Space (Axes r)) (eq : square (pad q W e) z = square (pad q W e) y) :
    Aligned (emit r y) (emit r z) := by
  apply h
  · simpa only [square,pad_root] using congrFun eq (root r)
  intro i
  simpa only [square,pad_read] using congrFun eq (e i).val

theorem pad_surjective {e : Ω ↪ Drop (root r)}
    (d : HasFDerivAt (square (pad q W e)) A.toContinuousLinearMap y) :
    Function.Surjective e := by
  intro i
  by_contra missing
  have k : ¬∃ j, (e j).val = i.val := fun ⟨j,h⟩ => missing ⟨j,Subtype.ext h⟩
  exact every_channel d i.val (by rw [pad,if_neg i.property,dif_neg k])

theorem slots (r : D) : Fintype.card (Drop (root r)) = 2 * Fintype.card D - 2 := by
  rw [show Fintype.card (Drop (root r)) = Fintype.card (Axes r) - 1 by simp [Drop],axes_card]
  omega

theorem count_slots [Fintype Ω] {e : Ω ↪ Drop (root r)}
    (d : HasFDerivAt (square (pad q W e)) A.toContinuousLinearMap y) :
    2 * Fintype.card D - 2 ≤ Fintype.card Ω := by
  rw [←slots r]
  exact Fintype.card_le_of_surjective e (pad_surjective d)

assert_kernel_only count_slots
end
end TetraStereo.Clar.Parity
