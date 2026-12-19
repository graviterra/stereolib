import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import Mathlib.Tactic.DeriveFintype

/-!
# Eight sites, with the two interfering bars replaced by a braced frame

A pair of axial anchors r,s replaces the bars a-b and c-d. The
other nine bars retain their original lengths.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

inductive Site | a | b | c | d | u | v | r | s
  deriving DecidableEq, Fintype
open Site

def edge : Site → Site → Bool
  | u, c | u, d | u, v | c, u | d, u | v, u => true
  | v, a | v, b | a, v | b, v => true
  | u, _ | _, u | v, _ | _, v => false
  | a,b | b,a | c,d | d,c => false
  | i, j => i != j

def Bond (i j : Site) := edge i j = true
instance : DecidableRel Bond := fun i j => inferInstanceAs (Decidable (edge i j = true))

noncomputable def base : Site → V
  | a => !₂[1,0,0]
  | b => !₂[-1,0,0]
  | c => !₂[0,2,3]
  | d => !₂[0,-2,3]
  | u => !₂[0,0,0]
  | v => !₂[0,0,3]
  | r => !₂[0,0,-1]
  | s => !₂[0,0,-2]

def sq : Site → Site → ℕ
  | a,b | b,a => 4
  | u,v | v,u => 9
  | c,d | d,c => 16
  | a,c | a,d | b,c | b,d | c,a | c,b | d,a | d,b => 14
  | a,u | b,u | u,a | u,b => 1
  | c,v | d,v | v,c | v,d => 4
  | a,v | b,v | v,a | v,b => 10
  | u,c | u,d | c,u | d,u => 13
  | r,a | r,b | a,r | b,r => 2
  | r,c | r,d | c,r | d,r => 20
  | r,u | u,r | r,s | s,r => 1
  | r,v | v,r => 16
  | s,a | s,b | a,s | b,s => 5
  | s,c | s,d | c,s | d,s => 29
  | s,u | u,s => 4
  | s,v | v,s => 25
  | _,_ => 0

set_option maxHeartbeats 800000 in
theorem base_sq (i j : Site) : table base (i,j) = sq i j := by
  cases i <;> cases j <;>
    norm_num [sq,table,base,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]

theorem base_injective : Function.Injective base := by
  have t : ∀ i j, sq i j = 0 → i = j := by decide
  intro i j eq
  apply t
  have e := base_sq i j
  rw [show table base (i,j) = 0 by simp [table,eq]] at e
  exact_mod_cast e.symm

assert_kernel_only base_sq
assert_kernel_only base_injective

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
