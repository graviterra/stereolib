import CyclicOximeRawAuxiliaryReader
import CyclicOximeCircuitReplay

namespace CyclicOximeSecondRingWitness
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary CyclicOximeRawAuxiliary
open private cyclopropyl from CyclicOximeCircuitReplay

private def molecule := (cyclopropyl 4).withExplicitHydrogens
private def route (rev : Bool) : Route :=
  let a := if rev then 3 else 1
  let b := if rev then 1 else 3
  ⟨0,4,2,a,[],b,[],11,[],6,[7,8,15],.methine⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- In the explicit cyclopropyl-substituted cyclobutanone oxime the
pendant wins in both imine-rooted views. Reversing the traversal swaps
the middle two positions. -/
theorem cyclopropyl_orders (rev : Bool) :
    invariantDonorOrder? molecule 0 (if rev then [3,2] else [1,2]) [(0,4)] =
      some (if rev then [6,3,1,11] else [6,1,3,11]) := by
  have ok : (CyclicOximeRawAuxiliaryReader.order? molecule (route rev)).isSome = true := by
    cases rev <;> decide
  obtain ⟨proof,_⟩ := Option.isSome_iff_exists.mp ok
  cases rev <;> exact proof.down

end CyclicOximeSecondRingWitness
assert_kernel_only CyclicOximeSecondRingWitness.cyclopropyl_orders
