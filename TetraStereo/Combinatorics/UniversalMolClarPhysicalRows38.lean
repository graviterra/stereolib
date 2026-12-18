import TetraStereo.Combinatorics.UniversalMolClarPhysicalSheets
import TetraStereo.Combinatorics.UniversalMolClarPhysicalStar38

/-! # A binary certificate for all two-site choices on 38 spins

Rows are indexed by the second endpoint of a twist from R0.
Each number stores the right bits, with R0 least significant.
The first matching fills in the left bits. The second matching
checks the twist. Comparing the two solutions gives a five-class
table away from the diagonal.
-/
namespace TetraStereo.Clar.Physical.Disk
open Finset Quantum Matching Patch38
open scoped Classical ComplexConjugate
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section

abbrev Site := Sites Idx
def origin : Site := .inr 0

def firstBits : Site → ℕ :=
  Sum.elim
    ![524286,0,2,524274,524278,50738,50722,34,524210,51122,50994,50210,1058,522162,55218,63410,
      33826,456626,325554]
    ![0,2,524278,524286,50738,34,524274,51122,50994,50722,1058,524210,55218,63410,50210,33826,
      522162,456626,325554]

def nextBits : Site → ℕ :=
  Sum.elim
    ![524286,0,2,511074,511078,524278,524262,34,511010,511206,523494,523750,1058,508962,515302,
      50210,33826,443426,312354]
    ![0,2,511078,524286,524278,34,511074,511206,523750,524262,1058,511010,515302,523494,50210,
      33826,508962,443426,312354]

def fill (d : Draw) (t : Site → ℕ) (i : Site) : Bits Idx :=
  Sum.elim (fun k => (t i).testBit (d.val.symm k).val) (fun k => (t i).testBit k.val)

theorem filled (d : Draw) (t : Site → ℕ) (i : Site) : fits d.val (fill d t i) := by
  intro k
  simp [fill]

def leftSheets : Sheets p q origin where
  row := fill p firstBits
  first := filled p firstBits
  second := by unfold fits; decide +kernel

def rightSheets : Sheets r s origin where
  row := fill r nextBits
  first := filled r nextBits
  second := by unfold fits; decide +kernel

def part : Site → Fin 5 :=
  Sum.elim
    ![0,0,0,1,1,2,2,0,1,3,4,2,0,1,3,1,0,1,1]
    ![0,0,1,0,2,0,1,3,4,2,0,1,3,3,0,0,1,1,1]

def flag (i j : Fin 5) : Bool := decide (i ≠ 0 ∧ j ≠ 0 ∧ (i ≠ j ∨ i = 4))

theorem lookup : ∀ i j : Site, i ≠ j →
    code leftSheets rightSheets i j = flag (part i) (part j) := by decide +kernel

assert_kernel_only leftSheets
assert_kernel_only rightSheets
assert_kernel_only lookup
end
end TetraStereo.Clar.Physical.Disk
