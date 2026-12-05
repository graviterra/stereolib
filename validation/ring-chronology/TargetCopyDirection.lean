import CoreCopyControl

/-! Molecular obstruction to keeping a target-bond copy solely according to
which end of the bond the caller supplied first. -/
namespace TargetCopyDirection
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
open private planWithCore? EndPlan.selection assembleEnds? from TetraStereo.Engine.RingAlkeneAuxiliary
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit
open private geometry from PendantBondDescriptor

/-- Use the production end plans and assembler, with two independent copy
choices. A true bit keeps the copy attached to that physical endpoint. -/
def plan? (m : RawMolecule) (p q : Nat) (first second : Bool) : Option BondPlan := do
  let edge := RingCoreCopies.joins [(p,q)]
  let drop := fun a b => (p == a && q == b && !first) || (p == b && q == a && !second)
  let rank := planWithCore? m (fun _ _ _ => some none) (RingCoreCopies.project edge drop)
  let l ← rank p q
  let r ← rank q p
  match EndPlan.selection l,EndPlan.selection r with
  | (a,b,.ranked),(x,y,.ranked) => return .coupled ⟨p,q,a,b,x,y⟩ .ranked .ranked
  | _,_ => assembleEnds? (fun _ => none) p q l r

/-- Both symmetric settings exactly reproduce the corresponding production
compiler with the same ordered input endpoints, on any molecule. -/
theorem symmetric_plan (m : RawMolecule) (p q : Nat) (retain : Bool) :
    plan? m p q retain retain = compile? m p q (!retain) := by
  have predicates : (fun a b : Nat => (p == a && q == b && !retain) || (p == b && q == a && !retain)) =
      RingCoreCopies.joins (if !retain then [(p,q)] else []) := by
    funext a b
    cases retain <;> simp [RingCoreCopies.joins]
  simp only [plan?,compile?,predicates]
  rfl

private def neutralRead (reverse first second : Bool) :=
  let m := PendantDonorTransfer.molecule .neutral true
  let g := geometry m .neutral false false false
  let p := if reverse then 1 else 0
  let q := if reverse then 0 else 1
  (plan? m p q first second).bind (BondPlan.outcome? (fun i => g.positions[i]?))


private def neutralDonor (first second : Bool) := do
  let m := PendantDonorTransfer.molecule .neutral true
  let root ← RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 0)
  let drop := fun a b => (a == 0 && b == 1 && !first) || (a == 1 && b == 0 && !second)
  let tree := RingCoreCopies.project (RingCoreCopies.joins [(0,1)]) drop root
  projectedDonorOrder? m 0 [4,5,2] tree

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
/-- The copy attached to atom 0 alone decides the priority of the two leading
carbon rays at the ring donor. The bit for the opposite endpoint is arbitrary. -/
theorem neutral_donor (first second : Bool) :
    neutralDonor first second = some (if first then [5,8,7,18] else [8,5,7,18]) := by
  cases first <;> cases second <;> decide +kernel

theorem donor_reversal_iff (first second : Bool) :
    neutralDonor first second = neutralDonor second first ↔ first = second := by
  rw [neutral_donor,neutral_donor]
  cases first <;> cases second <;> decide

private def checkLabels : IO Unit := do
  for reverse in [false,true] do
    for first in [false,true] do
      for second in [false,true] do
        let value := neutralRead reverse first second
        let keepAtZero := if reverse then second else first
        unless value == some (.alkene (if keepAtZero then .Z else .E)) do
          throw (IO.userError "directional whole-bond descriptor mismatch")
  IO.println "Eight directional whole-bond readings on the neutral fluoro ring match the copy at atom 0."

#eval checkLabels
end TargetCopyDirection
assert_kernel_only TargetCopyDirection.symmetric_plan
assert_kernel_only TargetCopyDirection.neutral_donor
assert_kernel_only TargetCopyDirection.donor_reversal_iff
