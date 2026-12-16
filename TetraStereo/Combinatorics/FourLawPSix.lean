import TetraStereo.Combinatorics.FourLawPMoment

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

def Collision (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) : Prop :=
  ∃ x y : G → Unit → ℂ, Rational x ∧ Rational y ∧ Deck k x y ∧
    ¬ ∃ a : G, y = fun u => x (a+u)

namespace Witness

def six (i : ZMod 6) : ℤ := ![1,3,2,-1,-3,-2] i
def rev (i : ZMod 6) : ℤ := ![1,-2,-3,-1,2,3] i
def first (i : ZMod 6) : ℤ := ![1,0,-1,-1,0,1] i
def second (i : ZMod 6) : ℤ := ![0,1,1,0,-1,-1] i

/-- The reflected six-cycle has the same translated products through
degree five. The certificate only tests 21 adjacent mixed moments. -/
theorem six_collision : Collision (ZMod 6) 5 := by
  refine ⟨data six,data rev,data_rat _,data_rat _,?_,data_diff ?_⟩
  · apply from_adjacent (A := first) (B := second)
    · unfold recurrence;decide +kernel
    · unfold recurrence;decide +kernel
    · decide +kernel
  decide +kernel

assert_kernel_only six_collision

end Witness

end Spectral

end Law

end
end TetraStereo.Four
