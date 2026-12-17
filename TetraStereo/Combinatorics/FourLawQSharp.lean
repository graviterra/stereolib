import TetraStereo.Combinatorics.FourLawQSix

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Select
variable {n : ℕ} [NeZero n] {x y : ZMod n → Bool}

namespace ElevenCert
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

def bx (j : ZMod 11) : ℤ := ![0,6,-4,1,-14,-9,0,0,0,0,0] j
def by' (j : ZMod 11) : ℤ := ![0,6,-9,-14,1,-4,0,0,0,0,0] j

theorem selects_x : Selectable Eleven.x := by
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply certificate 0 bx 100 (by decide) 1 (-1) (by decide +kernel)
  · decide +kernel
  exact fun u => u.ne_zero

theorem selects_y : Selectable Eleven.y := by
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply certificate 0 by' 100 (by decide) 1 (-1) (by decide +kernel)
  · decide +kernel
  exact fun u => u.ne_zero

/-- Both sides of the order-five collision satisfy the selector condition. -/
theorem sharp :
    Selectable Eleven.x ∧ Selectable Eleven.y ∧
    record 5 Eleven.x = record 5 Eleven.y ∧ Eleven.x ∉ views Eleven.y ∧
    parityCounts 6 Eleven.x ≠ parityCounts 6 Eleven.y :=
  ⟨selects_x,selects_y,Eleven.equal_five,Eleven.distinct,Eleven.apart⟩

assert_kernel_only sharp
end ElevenCert

end Select
end Spectral

end Law

end
end TetraStereo.Four
