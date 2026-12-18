import TetraStereo.Combinatorics.FourLawVTail

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Closing
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {u : (ZMod p)ˣ}

/-- This test uses only the order of the multiplier. -/
def Large (u : (ZMod p)ˣ) : Prop := (p - orderOf u) ^ 3 < (orderOf u) ^ 5

theorem large_closes (h : Large u) : Closes u := by
  apply closes
  have e : Fintype.card (Cyc u) = orderOf u := Fintype.card_zpowers
  rw [e]
  have le : orderOf u ≤ p := by
    have l : orderOf u ≤ Nat.card (ZMod p)ˣ := orderOf_le_card
    rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at l
    omega
  have a : ((↑(p - orderOf u) : ℝ)) ^ 3 < (orderOf u : ℝ) ^ 5 := by
    unfold Large at h
    exact_mod_cast h
  rwa [Nat.cast_sub le] at a

theorem large_six (hp : Odd p) (hx : Around x u) (h : Large u) (y : ZMod p → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y :=
  symmetry_six hp hx (large_closes h) y

assert_kernel_only large_six
#print axioms large_six

end Closing
end Spectral

end Law

end
end TetraStereo.Four
