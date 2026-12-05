import ExpandedMethylene

/-! Different openings along a single unbranched saturated arc can
reverse, erase or preserve the donor order of a neutral ring. -/
namespace FluoroalkylCut
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open LocalizedGenericMarkedRecalculation (Geometry readback?)
open private tetraOrderIn? from TetraStereo.Engine.RingAlkeneAuxiliary
open private relative_readback from TetraStereo.Engine.RingOccurrenceHandParity

private def single (a b : Nat) : RawBond := ⟨a,b,.single⟩

/-- Carbon 0 is the tetrahedral donor, ring carbons run from 0 through
r-1, fluorine is attached at r-1, and the side chain begins at r.
There are r+side carbons and one fluorine. -/
def skeleton (r side : Nat) : RawMolecule :=
  { atoms := List.replicate (r+side) (.aliphatic .C) ++ [.aliphatic .F]
    bonds := (List.range (r-1)).map (fun i => single i (i+1)) ++
      [single (r-1) 0,single (r-1) (r+side),single 0 r] ++
      (List.range' r (side-1)).map (fun i => single i (i+1)) }

def rank? (m : RawMolecule) := do
  let t ← RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 0)
  tetraOrderIn? m t (canonicalCenterRoot 0)

def intact := (skeleton 8 4).withExplicitHydrogens

/-- j=0..4 names the five consecutive CH₂–CH₂ bonds, starting one
bond away from the donor. Atom 7, which bears fluorine, stays attached. -/
def opened (j : Fin 5) := RingOpeningDonor.cutAndCap (skeleton 8 4) (j.val+1) (j.val+2)

def expected (j : Fin 5) : Option (List Nat) :=
  if j.val < 2 then some [7,8,1,15] else if j.val = 2 then none else some [7,1,8,15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem closed_order : rank? intact = some [7,1,8,13] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_internal_cuts (j : Fin 5) : rank? (opened j) = expected j := by
  fin_cases j <;> decide +kernel

/-- Reuse the ring coordinates on the four donor neighbours after
materialization moves the donor hydrogen from index 13 to 15. -/
def toRing (i : Nat) := if i = 15 then 13 else i

theorem all_hands (j : Fin 5) (g : Geometry) :
    (rank? (opened j)).bind (readback? (g ∘ toRing)) =
      let closed := (rank? intact).bind (readback? g)
      if j.val < 2 then closed.map RS.swap else if j.val = 2 then none else closed := by
  rw [all_internal_cuts,closed_order]
  have swap := relative_readback g (xs := [7,1,8,13]) (ys := [7,8,1,13])
    (List.Perm.cons _ (.swap _ _ _)) rfl (by decide)
  fin_cases j <;> first | exact swap | rfl

end FluoroalkylCut
assert_kernel_only FluoroalkylCut.closed_order
assert_kernel_only FluoroalkylCut.all_internal_cuts
assert_kernel_only FluoroalkylCut.all_hands
