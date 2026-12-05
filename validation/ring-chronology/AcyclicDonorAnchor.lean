import TargetCopyDirection

/-! A direct Rule 1a control for a marked alkene. The independent comparison
starts at the physical carbinol without a marked bond or a copy-policy input. -/
namespace AcyclicDonorAnchor
open TetraStereo.OneCenter TetraStereo.Engine
open private neutralDonor from TargetCopyDirection
open private acyclic hydrogen donorOrder? from CoreCopyControl
open private comparisonRoot? tetraOrderIn? from TetraStereo.Engine.RingAlkeneAuxiliary

private def direct? (left : Bool) := do
  let site := if left then 4 else 11
  let root ← comparisonRoot? acyclic site
  tetraOrderIn? acyclic root (canonicalCenterRoot site)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Both independent donor roots have four strictly ordered physical rays
under Rule 1a. Atom IDs refer to the explicit-hydrogen control molecule. -/
theorem direct_orders (left : Bool) : direct? left = some (if left then
    [9,3,5,hydrogen acyclic 4] else [16,10,12,hydrogen acyclic 11]) := by
  cases left <;> decide +kernel

/-- On either carbinol, agreement with the separate direct-root calculation
characterizes retention among the two symmetric target-copy treatments. -/
theorem agrees_iff (left once : Bool) :
    donorOrder? left once = direct? left ↔ once = false := by
  rw [CoreCopyControl.acyclic_donor_orders, direct_orders]
  cases left <;> cases once <;> simp

private def auxiliary? (left first second : Bool) := do
  let tree ← comparisonRoot? acyclic 0
  let edge := RingCoreCopies.joins [(0,1)]
  let drop := fun a b => (0 == a && 1 == b && !first) || (0 == b && 1 == a && !second)
  let view := RingCoreCopies.project edge drop tree
  RingAlkeneAuxiliary.projectedDonorOrder? acyclic 0 (if left then [3,4] else [10,11]) view

private theorem symmetric_auxiliary (left keep : Bool) :
    auxiliary? left keep keep = donorOrder? left (!keep) := by
  have same : (fun a b : Nat => (0 == a && 1 == b && !keep) || (0 == b && 1 == a && !keep)) =
      (fun a b => !keep && RingCoreCopies.joins [(0,1)] a b) := by
    funext a b
    cases keep <;> simp [RingCoreCopies.joins]
  simp only [auxiliary?,donorOrder?,same]

/-- Among fixed pairs of endpoint switches, exactly one choice preserves the
neutral ring order on swapping the switches and the independent Rule 1a order
at either chosen carbinol on the acyclic control. -/
theorem unique_setting (left first second : Bool) :
    (neutralDonor first second = neutralDonor second first ∧
      auxiliary? left first second = direct? left) ↔ first = true ∧ second = true := by
  rw [TargetCopyDirection.donor_reversal_iff]
  constructor
  · rintro ⟨rfl, h⟩
    rw [symmetric_auxiliary, agrees_iff] at h
    cases first <;> simp_all
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl, (symmetric_auxiliary left true).trans ((agrees_iff left false).2 rfl)⟩

end AcyclicDonorAnchor
assert_kernel_only AcyclicDonorAnchor.direct_orders
assert_kernel_only AcyclicDonorAnchor.agrees_iff
assert_kernel_only AcyclicDonorAnchor.unique_setting
