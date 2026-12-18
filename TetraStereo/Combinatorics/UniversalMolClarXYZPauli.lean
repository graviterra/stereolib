import TetraStereo.Combinatorics.UniversalMolClarXYZMinimum
import TetraStereo.Combinatorics.UniversalMolClarPlaneSharp

/-! # The optimal alphabet is attained by the three ordinary Pauli axes -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Inertia Quantum

def letter (p : Axis) : Letter := if p = 0 then .Z else if p = 1 then .X else .Y
def outcome (p : Axis) (s : Bool) := if p = 2 then !s else s

theorem eigenbra (p : Axis) (s j : Bool) :
    ∑ b, gate p s b * pauli (letter p) b j =
      (sign (outcome p s) : ℂ) * gate p s j := by
  have h : ∑ b, raw p s b * pauli (letter p) b j =
      (sign (outcome p s) : ℂ) * raw p s j := by
    rw [Fintype.sum_bool]
    fin_cases p <;> cases s <;> cases j <;>
      apply Complex.ext <;> norm_num [letter,outcome,pauli,Inertia.entry,sign,show (0 : Axis) ≠ 2 by decide,show (1 : Axis) ≠ 2 by decide,show (2 : Axis) ≠ 1 by decide,show (2 : Axis) ≠ 0 by decide,raw,spin,slope,cell,gs,embed] <;> rfl
  simp only [gate,mul_assoc,←mul_sum,h]
  ring

variable {I : Type*} [Fintype I] {E : I → I → Prop}
theorem sharp (c : Chart E) (n : 1 < Fintype.card (Drawing E)) :
    Plane.Fails E ∧ Product.Basis (setting c) ∧
    (∀ z i j, ∑ b, setting c z i b * pauli (letter (shade c i)) b j =
      (sign (outcome (shade c i) (z i)) : ℂ) * setting c z i j) ∧
    (∃ S : Finset (Bits I), S.card = Fintype.card (Drawing E)^2 - 1 ∧
      Four.Complete E (fun z : ↥S => observe c z.val)) :=
  ⟨Plane.two_axes c n,physical_basis c,fun _ _ _ => eigenbra _ _ _,minimum c⟩

assert_kernel_only eigenbra
assert_kernel_only sharp
end
end TetraStereo.Clar.XYZ
