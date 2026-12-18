import TetraStereo.Combinatorics.UniversalMolClarAceneChart

/-! # A perfect matching for each choice of the rung -/
namespace TetraStereo.Clar.Acene
open Finset Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {h : ℕ} {i j k : Fin (h+1)} {b : Fin h}

def mate (j : Rail h) : Index h → Index h :=
  Sum.elim (j.insertNth (A j) C) (fun i => A (j.succAbove i))

@[simp] theorem mate_rung (j : Rail h) : mate j (A j) = A j := by simp [mate,A]
@[simp] theorem mate_side (j : Rail h) (i : Fin h) :
    mate j (A (j.succAbove i)) = C i := by simp [mate,A]
@[simp] theorem mate_other (j : Rail h) (i : Fin h) :
    mate j (C i) = A (j.succAbove i) := rfl

theorem involution (j : Rail h) : Function.Involutive (mate j) := by
  rintro (k|i)
  · change mate j (mate j (A k)) = A k
    rcases eq_or_ne k j with rfl|n
    · simp
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq n
    simp
  change mate j (mate j (C i)) = C i
  simp

theorem side (j : Rail h) (i : Fin h) :
    j.succAbove i = i.castSucc ∨ j.succAbove i = i.succ := by
  exact (lt_or_ge i.castSucc j).imp (j.succAbove_of_castSucc_lt i) (j.succAbove_of_le_castSucc i)

def drawing (j : Rail h) : Drawing (graph h) where
  val := ⟨mate j,mate j,involution j,involution j⟩
  property := by
    rintro (k|i)
    · change graph h (A k) (mate j (A k))
      rcases eq_or_ne k j with rfl|n
      · rw [mate_rung];exact rung _
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq n
      rw [mate_side]
      exact (wing _ _ (side j i)).2
    exact (wing _ _ (side j i)).1

theorem apply (j : Rail h) (r : Index h) : (drawing j).val r = mate j r := rfl
theorem unique_rung (j k : Rail h) : mate j (A k) = A k ↔ k = j := by
  rcases eq_or_ne k j with rfl|n
  · simp
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq n
  rw [mate_side]
  simp [C,A,n]

theorem injective : Function.Injective (drawing (h := h)) := by
  intro i j e
  apply (unique_rung j i).mp
  rw [←apply,←e,apply,mate_rung]

assert_kernel_only drawing
assert_kernel_only injective
end
end TetraStereo.Clar.Acene
