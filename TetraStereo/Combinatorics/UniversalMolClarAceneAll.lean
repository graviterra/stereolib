import TetraStereo.Combinatorics.UniversalMolClarAceneGap

/-! # The vertical displacement forces exactly one rung -/
namespace TetraStereo.Clar.Acene
open Finset Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {h : ℕ} {i j k : Fin (h+1)} {b : Fin h}

theorem axis (x y : Index h) :
    rowL y = north (rowR x) ↔ ∃ j : Rail h, x = A j ∧ y = A j := by
  rcases x with x|x <;> rcases y with y|y <;>
    norm_num [rowL,rowR,A,north,←Fin.ext_iff,reduceCtorEq] <;> grind

theorem notch (j : Rail h) : XYZ.poles (horizontal h) (drawing j) = {A j} := by
  ext x
  rw [XYZ.pole,mem_singleton,apply]
  change rowL (mate j x) = north (rowR x) ↔ _
  rw [axis]
  constructor
  · rintro ⟨k,rfl,e⟩
    rw [(unique_rung j k).mp e]
  rintro rfl
  exact ⟨_,rfl,mate_rung _⟩

theorem complete (P : Drawing (graph h)) : ∃ j, drawing j = P := by
  have t := XYZ.conserved (horizontal h) P (drawing 0)
  rw [notch,card_singleton] at t
  obtain ⟨x,e⟩ := card_eq_one.mp t
  have m := XYZ.pole.mp (show x ∈ XYZ.poles (horizontal h) P by simp [e])
  obtain ⟨j,rfl,_⟩ := (axis x (P.val x)).mp m
  exact ⟨j,XYZ.poles_inj (horizontal h) ((notch j).trans e.symm)⟩

def position (P : Drawing (graph h)) := (complete P).choose
@[simp] theorem at_position (P : Drawing (graph h)) : drawing (position P) = P := (complete P).choose_spec
@[simp] theorem at_drawing (j : Rail h) : position (drawing j) = j :=
  injective (at_position (drawing j))

theorem drawings (h : ℕ) : Fintype.card (Drawing (graph h)) = h+1 := by
  rw [←Fintype.card_congr (Equiv.ofBijective drawing ⟨injective,complete⟩ : Rail h ≃ _)]
  exact Fintype.card_fin _

assert_kernel_only complete
assert_kernel_only drawings
end
end TetraStereo.Clar.Acene
