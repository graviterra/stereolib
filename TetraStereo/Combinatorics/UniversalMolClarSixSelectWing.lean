import TetraStereo.Combinatorics.UniversalMolClarSixSelectHeld

/-! # Two joint probabilities that differ at just one label
-/
namespace TetraStereo.Clar.Six.Selection
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I]

def second (j : Sites I) : Bits I := fun i => decide (i = j)
def wing (j : Sites I) (t : Sites I × Bool → ℕ) := Function.update (ratios false t) j Complex.I

theorem joint (j : Sites I) (t : Sites I × Bool → ℕ) (o : Bool) :
    (fun i => Physical.projector (localRow (wing j t i) (if o then second j i else first I i))) =
    Function.update (cell ∘ ratios false t) j (Physical.projector (localRow Complex.I o)) := by
  funext i
  by_cases h : i = j
  · rw [h,wing,Function.update_self,Function.update_self]
    cases o <;> simp [first,second]
  rw [wing,Function.update_of_ne h,Function.update_of_ne h]
  cases o <;> simp [first,second,h,cell]

variable [Fintype I]

theorem resolve (j : Sites I) (t : Sites I × Bool → ℕ) (o : Bool) :
    raw (wing j t) (if o then second j else first I) =
      held j eye t + scaled (if o then 1 else -1) (held j (pauli Letter.Y) t) := by
  have m : Physical.projector (localRow Complex.I o) =
      eye + scaled (if o then 1 else -1) (pauli Letter.Y) := by
    funext x y
    cases o <;> cases x <;> cases y <;>
      simp [Physical.projector,localRow,eye,scaled,pauli,entry,Inertia.sign]
  rw [raw,show (fun i => Physical.projector (localRow (wing j t i)
    ((if o then second j else first I) i))) =
      Function.update (cell ∘ ratios false t) j (Physical.projector (localRow Complex.I o)) from
        by cases o; exact joint j t false; exact joint j t true,m]
  funext x y
  simp only [held,Pi.add_apply,inserted,scaled]
  ring

theorem joint_split {j : Sites I} {t : Sites I × Bool → ℕ} {D E : Obs (Bits I)}
    (a : pair D (Product.effect (setting (wing j t) (first I))) =
      pair E (Product.effect (setting (wing j t) (first I))))
    (b : pair D (Product.effect (setting (wing j t) (second j))) =
      pair E (Product.effect (setting (wing j t) (second j)))) :
    pair D (held j eye t) = pair E (held j eye t) ∧
      pair D (held j (pauli Letter.Y) t) = pair E (held j (pauli Letter.Y) t) := by
  have r (o : Bool) :
      pair D (raw (wing j t) (if o then second j else first I)) =
      pair E (raw (wing j t) (if o then second j else first I)) := by
    cases o
    · exact lab_iff.mp a
    exact lab_iff.mp b
  simp only [resolve,pair_add,pair_scaled] at r
  have x := r false
  have y := r true
  simp only [Bool.false_eq_true,if_false,if_true] at x y
  constructor
  · linear_combination (x+y)/2
  linear_combination (y-x)/2

assert_kernel_only joint_split
end
end TetraStereo.Clar.Six.Selection
