import TetraStereo.Combinatorics.FourLawPResults

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Select
variable {n : ℕ} [NeZero n] {x y : ZMod n → Bool}

abbrev Dir (n : ℕ) := (ZMod n)ˣ

def rev (n : ℕ) : Steps n := Additive.ofMul (-1 : Dir n)

def profile (x : ZMod n → Bool) (d : Steps n) (j : ZMod n) : ℂ :=
  read [0,j] d.toMul x

theorem change_step (x : ZMod n → Bool) (j : ZMod n) (d u : Dir n) :
    read [0,j] (u*d) x = read [0,j*u.val] d x := by
  rw [← signed_read,← signed_read,rescale x j (u*d),rescale x (j*u.val) d,
    Units.val_mul,mul_assoc]

theorem reflect_pair (x : ZMod n → Bool) (j : ZMod n) (d : Dir n) :
    read [0,j] (-d) x = read [0,j] d x := by
  rw [← signed_read,← signed_read,rescale x j (-d),rescale x j d,Units.val_neg,mul_neg]
  unfold signedPair
  apply congrArg (Int.cast (R := ℝ))
  refine Fintype.sum_equiv (Equiv.addRight (-(j*d.val))) _ _ fun i => ?_
  change _ = (if x ((i + -(j*d.val))*1) then (1:ℤ) else -1) * _
  simp only [Equiv.coe_addRight,mul_one,neg_add_cancel_right,mul_comm]

theorem reflect_selector (c : ℝ) (b : ZMod n → ℝ) (x : ZMod n → Bool) (d : Dir n) :
    selector c b (-d) x = selector c b d x := by
  simp only [selector,reflect_pair]

omit [NeZero n] in
theorem opposite (hn : 3 ≤ n) (a : Dir n) : -a ≠ a := by
  intro e
  have h : (-1 : Dir n) = 1 := mul_right_cancel (b := a) (by simpa using e)
  have t : -(1:ZMod n) = 1 := by simpa using congrArg Units.val h
  have w : ((2:ℕ) : ZMod n) = 0 := by
    rw [show ((2:ℕ) : ZMod n) = 1+1 by norm_num]
    nth_rw 1 [← t]
    exact neg_add_cancel _
  rw [ZMod.natCast_eq_zero_iff] at w
  have := Nat.le_of_dvd (by decide : 0 < 2) w
  omega

omit [NeZero n] in
theorem pin (hn : 3 ≤ n) {a b : Dir n} {f : Signal n} (picks : Picks f x a b)
    (symm : f (-a) x = f a x) : b = -a := by
  by_contra h
  have ha := picks.1
  simp [picks.2,opposite hn,ha,Ne.symm h] at symm

/-- The step-frequency obstruction. Only characters insensitive to the
reversal of a step can be detected by a two-site correlation. -/
def Blind (x : ZMod n → Bool) (s : AddChar (Steps n) ℂ) : Prop :=
  s ≠ 0 ∧ s (rev n) = 1 ∧ ∀ j, coeff (profile x) s j = 0

assert_kernel_only pin

end Select
end Spectral

end Law

end
end TetraStereo.Four
