import Mathlib.Tactic.FinCases
import TetraStereo.Combinatorics.UniversalMolResonanceTriple

/-! # Four matchings of one fused ring system in source order -/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
open Equiv

def source := "c12c3c4c5c6c1c7c8ccccc8c2ccc3ccc4ccc5ccc6cc7"

def P : Perm (Fin 14) where
  toFun := ![1,11,0,3,4,5,6,7,8,9,10,12,2,13]
  invFun := ![2,0,12,3,4,5,6,7,8,9,10,1,11,13]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def Q : Perm (Fin 14) where
  toFun := ![8,2,0,3,4,5,6,7,9,1,10,11,12,13]
  invFun := ![2,9,1,3,4,5,6,7,0,8,10,11,12,13]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def R : Perm (Fin 14) where
  toFun := ![0,11,2,4,5,6,7,8,9,1,10,12,13,3]
  invFun := ![0,9,2,13,3,4,5,6,7,8,10,1,11,12]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def S : Perm (Fin 14) where
  toFun := ![0,1,2,6,4,5,7,8,9,10,11,12,13,3]
  invFun := ![0,1,2,13,4,5,3,6,7,8,9,10,11,12]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

assert_kernel_only P
assert_kernel_only Q
assert_kernel_only R
assert_kernel_only S
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
