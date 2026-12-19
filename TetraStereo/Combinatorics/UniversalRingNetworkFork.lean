import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import Mathlib.Tactic.DeriveFintype

/-!
# Six sites with two mutually exclusive modes

The labelled core a,b,c,d is a tetrahedron. The remaining five edges
are u-c, u-d, v-a, v-b and u-v. The two additional sites start at
midpoints of opposite edges of the core.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Fork
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

inductive Site | a | b | c | d | u | v
  deriving DecidableEq, Fintype
open Site

def edge : Site → Site → Bool
  | u, c | u, d | u, v | c, u | d, u | v, u => true
  | v, a | v, b | a, v | b, v => true
  | u, _ | _, u | v, _ | _, v => false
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

def sq : Site → Site → ℕ
  | a,b | b,a => 4
  | u,v | v,u => 9
  | c,d | d,c => 16
  | a,c | a,d | b,c | b,d | c,a | c,b | d,a | d,b => 14
  | a,u | b,u | u,a | u,b => 1
  | c,v | d,v | v,c | v,d => 4
  | a,v | b,v | v,a | v,b => 10
  | u,c | u,d | c,u | d,u => 13
  | _,_ => 0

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

end TetraStereo.Combinatorics.RingBoundary.Network.Fork
