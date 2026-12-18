import TetraStereo.Combinatorics.UniversalMolClarSixSwitch
import TetraStereo.Combinatorics.UniversalMolClarSixAttest
import TetraStereo.Combinatorics.UniversalMolClarSixUpper
import TetraStereo.Combinatorics.UniversalMolClarPatch38

/-! # The 38-site subpatch and its two disjoint extensions

The remaining right sites are R0,R1,R2,R3,R4,R7 in this order.
The two auxiliary matchings differ on only the hexagon through
R0,L0,R3,L5,R4,L1. The three other dimers stay fixed.
-/
namespace TetraStereo.Clar.Patch50.Extension
open Equiv Six
noncomputable section
set_option maxRecDepth 6000

abbrev Core := Patch38.Idx
abbrev Rest := Fin 6

def left : Core ⊕ Rest ≃ Idx where
  toFun := Sum.elim ![6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
    ![0,1,2,3,4,5]
  invFun := ![.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,
    .inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,
    .inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18]
  left_inv := by unfold Function.LeftInverse;decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse;decide +kernel

def right : Core ⊕ Rest ≃ Idx where
  toFun := Sum.elim ![5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
    ![0,1,2,3,4,7]
  invFun := ![.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inl 0,.inl 1,.inr 5,
    .inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,
    .inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18]
  left_inv := by unfold Function.LeftInverse;decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse;decide +kernel

theorem coordinates :
    (∀ i, L (left (.inl i)) = Patch38.leftPos i) ∧
    (∀ i, R (right (.inl i)) = Patch38.rightPos i) := by decide +kernel

theorem induced : ∀ i j, G.edge (right (.inl i)) (left (.inl j)) ↔ Patch38.G.edge i j := by
  unfold Patch.edge
  decide +kernel

def u : Perm Rest where
  toFun := ![0,2,3,5,1,4]
  invFun := ![0,4,1,2,5,3]
  left_inv := by unfold Function.LeftInverse;decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse;decide +kernel

def v : Perm Rest where
  toFun := ![1,2,3,0,5,4]
  invFun := ![3,0,1,2,5,4]
  left_inv := by unfold Function.LeftInverse;decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse;decide +kernel

def inclusion : Inlay Core Rest Idx := ⟨left,right⟩
def core : Quad Core := ⟨Patch38.P,Patch38.Q,Patch38.R,Patch38.S⟩

theorem legal : core.Legal Patch38.G.edge :=
  ⟨Patch38.allowedP,Patch38.allowedQ,Patch38.allowedR,Patch38.allowedS⟩

theorem first : Describes (witnesses 36) (inclusion.extend core u) := by
  unfold Describes
  decide +kernel

theorem second : Describes (witnesses 38) (inclusion.extend core v) := by
  unfold Describes
  decide +kernel

assert_kernel_only coordinates
assert_kernel_only induced
assert_kernel_only first
assert_kernel_only second
end
end TetraStereo.Clar.Patch50.Extension
