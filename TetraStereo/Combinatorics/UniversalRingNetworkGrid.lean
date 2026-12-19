import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import Mathlib.Tactic.DeriveFintype

/-!
# A four-regular bipartite witness on two skew lines

This is a metric framework. The two edge colours used in the reconstruction
test have equal incidence counts but do not prescribe chemical bond order.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Grid
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

inductive Site | a | b | c | d | u | v | r | s
  deriving DecidableEq, Fintype
open Site


def side : Site → Bool
  | a | b | u | r => false
  | _ => true

def edge (i j : Site) : Bool := side i != side j

def Bond (i j : Site) := edge i j = true
instance : DecidableRel Bond := fun i j => inferInstanceAs (Decidable (edge i j = true))

theorem degree : ∀ i, (Finset.univ.filter (Bond i)).card = 4 := by decide

noncomputable def base : Site → V
  | a => !₂[1,0,0]
  | b => !₂[-1,0,0]
  | c => !₂[0,2,8]
  | d => !₂[0,-2,8]
  | u => !₂[4,0,0]
  | r => !₂[-4,0,0]
  | v => !₂[0,7,8]
  | s => !₂[0,-7,8]

def sq : Site → Site → ℕ
  | a,b | b,a => 4
  | u,r | r,u => 64
  | c,d | d,c => 16
  | v,s | s,v => 196
  | a,u | b,r | u,a | r,b => 9
  | a,r | b,u | r,a | u,b => 25
  | c,v | d,s | v,c | s,d => 25
  | c,s | d,v | s,c | v,d => 81
  | a,c | a,d | b,c | b,d | c,a | c,b | d,a | d,b => 69
  | a,v | a,s | b,v | b,s | v,a | v,b | s,a | s,b => 114
  | u,c | u,d | r,c | r,d | c,u | c,r | d,u | d,r => 84
  | u,v | u,s | r,v | r,s | v,u | v,r | s,u | s,r => 129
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

assert_kernel_only degree
assert_kernel_only base_sq
assert_kernel_only base_injective

end TetraStereo.Combinatorics.RingBoundary.Network.Grid
