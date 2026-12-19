import TetraStereo.Combinatorics.UniversalRingNetworkFast
import TetraStereo.Combinatorics.UniversalRingNetworkForkGroup

/-!
# All markable subgroups in the six-site example

The entry point takes the six sites, the bond relation, and rational
squared distances. The ambient group has four elements. The orbit
test needs only the sixteen subsets of that group.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Fork
open Equiv Site

def atomList : List Site := [a,b,c,d,u,v]
def inputD (ij : Site × Site) : ℚ := sq ij.1 ij.2

theorem atomList_full : ∀ i, i ∈ atomList := by decide

theorem inputD_eq : (fun ij => (inputD ij : ℝ)) = table base := by
  funext ij
  rcases ij with ⟨i,j⟩
  simp [inputD,base_sq]

theorem ambient_four : ambient atomList Bond inputD = {1,A,B,AB} := by
  ext g
  rw [ambient_iff atomList Bond inputD atomList_full inputD_eq,all_candidates]
  simp

def forkMasks : Finset (Finset (Perm Site)) := {{1,A},{1,B},{1,A,B,AB}}

-- Runtime checks from the raw bond and squared-distance inputs.
-- The geometric spectrum and decoder answers have separate proofs.
#guard (fastGroups atomList Bond inputD).card == 5
assert_kernel_only atomList_full
assert_kernel_only inputD_eq
assert_kernel_only ambient_four

end TetraStereo.Combinatorics.RingBoundary.Network.Fork
