import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import TetraStereo.Combinatorics.UniversalRingNetworkPalette
import Mathlib.Tactic.DeriveFintype

/-!
# Hydroquinone with all six hydrogen atoms explicit

The first bit selects an end of the para axis. The second bit on each
flank carbon and its hydrogen selects a side of this axis.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open Equiv

inductive Role
  | ipso | oxy | tail | flank (y : Bool) | ringH (y : Bool)
  deriving DecidableEq, Fintype
open Role

abbrev Site := Bool × Role

def edge : Site → Site → Bool
  | (x,ipso), (u,oxy) | (x,oxy), (u,ipso)
  | (x,oxy), (u,tail) | (x,tail), (u,oxy)
  | (x,ipso), (u,flank _) | (x,flank _), (u,ipso) => x == u
  | (x,flank y), (u,ringH v) | (x,ringH y), (u,flank v) => x == u && y == v
  | (x,flank y), (u,flank v) => x != u && y == v
  | _, _ => false

def Bond (i j : Site) := edge i j = true
instance : DecidableRel Bond := fun i j => inferInstanceAs (Decidable (edge i j = true))

def flipY : Role → Role
  | flank y => flank (!y)
  | ringH y => ringH (!y)
  | r => r

private theorem flipY_twice (r : Role) : flipY (flipY r) = r := by
  cases r <;> simp [flipY]

def A : Perm Site where
  toFun i := (i.1,flipY i.2)
  invFun i := (i.1,flipY i.2)
  left_inv i := by simp [flipY_twice]
  right_inv i := by simp [flipY_twice]

def B : Perm Site where
  toFun i := (!i.1,i.2)
  invFun i := (!i.1,i.2)
  left_inv i := by simp
  right_inv i := by simp

def AB : Perm Site := A * B

theorem simple : (∀ i, ¬ Bond i i) ∧ (∀ i j, Bond i j ↔ Bond j i) := by decide

assert_kernel_only simple

end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
