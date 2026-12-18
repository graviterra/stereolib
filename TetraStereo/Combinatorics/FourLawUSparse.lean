import TetraStereo.Combinatorics.FourLawUEnvelope

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}
variable [Fact p.Prime] {v : Word p}

/-- Four or fewer marks in arbitrarily long prime rings. -/
theorem four (v : Word p) (lo : 1 ≤ (ones v).card) (hi : (ones v).card ≤ 4) : Wins v := by
  let k := (ones v).card
  have pos : 0 < (k:ℝ) := by exact_mod_cast lo
  refine certificate v k rfl 1 (-5) 6 0 0 0 (36*k) ?_ ?_ ?_
  · intro m hm
    by_cases z : m = 0
    · simp [floorQ,gain,z]
    have sub : k-m ≤ 3 := by unfold k;omega
    have r : (k:ℝ)-m = ↑(k-m) := (Nat.cast_sub hm).symm
    unfold floorQ gain poly
    rw [r]
    generalize k-m = j at sub ⊢
    interval_cases j <;> norm_num
  · simp [floorQ,gain,poly]
    linarith
  · simp;exact lo

theorem five (v : Word p) (e : (ones v).card = 5) (le : p ≤ 34) : Wins v := by
  refine certificate v 5 e 13 (-80) 117 0 (-81) 0 (5*13689) ?_ ?_ ?_
  · intro m hm; interval_cases m <;> norm_num [floorQ,gain,poly]
  · norm_num [floorQ,gain,poly]
  · have g : ((p-1:ℕ):ℝ) ≤ 33 := by exact_mod_cast (show p-1 ≤ 33 by omega)
    norm_num
    linarith

theorem balanced (v : Word 13) (e : (ones v).card = 6) : Wins v := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine certificate v 6 e 1 (-7) 12 (-48) 32 (-8) 960 ?_ ?_ ?_
  · intro m hm;interval_cases m <;> norm_num [floorQ,gain,poly]
  · norm_num [floorQ,gain,poly]
  · norm_num

assert_kernel_only four
assert_kernel_only five
assert_kernel_only balanced

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
