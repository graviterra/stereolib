import TetraStereo.Examples.CumuleneRingEndParity

/-! The order-zero public reading, including its constitutional arm check,
reduces in the kernel. -/
namespace TetraStereo.Examples.CumuleneRingFamily.EndCertificates
open Engine

set_option maxRecDepth 20000 in
set_option maxHeartbeats 600000 in
private theorem zero_order : ringArmAgreement? 0 = some () := by decide +kernel

theorem public_base (s : RingCoreCopies.Edges) (sub : s.Sublist (interior 0)) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule 0) (geometry 0 (molecule 0)) 0 (far 0) s =
      some (expected 0 (s == interior 0)) :=
  public_of_arm_agreement 0 zero_order s sub

end TetraStereo.Examples.CumuleneRingFamily.EndCertificates
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.EndCertificates.public_base
