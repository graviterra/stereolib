import TetraStereo.Combinatorics.UniversalRecoverCollisionMoments
import TetraStereo.Combinatorics.UniversalRecoverCollisionRepeat

/-! # Reading the two blocks, with arbitrary timing for the modulo-five statistic -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
variable {n : ℕ} [NeZero n]

/-- At positive times the two consecutive gcds determine the observation. -/
theorem balance_gcd (w : ZMod n → Bool) {t : ℕ} (pos : 0 < t) :
    2 * traffic w t + spread w ((t-1).gcd n) = spread w 1 + spread w (t.gcd n) := by
  rw [← spread_gcd,← spread_gcd]
  simpa only [Nat.sub_add_cancel pos] using balance w (t-1)

namespace Collision
open Finset

def readings (w : ZMod n → Bool) (t : ℕ) :=
  (traffic w 1, traffic w 2, traffic w 3, traffic w t)

private theorem atBlock (w : ℕ → Bool) (hw : weight 245 w = 41)
    (hm : mom (Defect.register 245 w) 5 = 827)
    {t : ℕ} (ht : 0 < t) (h : t.gcd 245 = 5) (j : (t-1).gcd 245 = 1) :
    readings (Defect.register 245 w) t = (16728,8364,8364,5910) := by
  let z := Defect.register 245 w
  have u : upCount z = 41 := (upCount_register w).trans hw
  have a : traffic z 1 = 16728 := by rw [count_pairs,u]
  have b : spread z 1 = 16728 := (traffic_one z).symm.trans a
  have c := balance_gcd z (by decide : 0 < 2)
  have d := balance_gcd z (by decide : 0 < 3)
  have e := balance_gcd z ht
  have f := spread_mom z (by decide : 5 ∣ 245)
  change 2 * traffic z 2 + spread z 1 = spread z 1 + spread z 1 at c
  change 2 * traffic z 3 + spread z 1 = spread z 1 + spread z 1 at d
  change mom z 5 = 827 at hm
  rw [h,j] at e
  rw [u,hm] at f
  change readings z t = _
  simp only [readings,Prod.mk.injEq]
  omega

private theorem seventh (w : ℕ → Bool) (hw : weight 245 w = 41) :
    traffic (Defect.register 245 w) 7 + 7 * mom (Defect.register 245 w) 7 = 10045 := by
  let z := Defect.register 245 w
  have e := balance_gcd z (by decide : 0 < 7)
  change 2 * traffic z 7 + spread z 1 = spread z 1 + spread z 7 at e
  have f := spread_mom z (by decide : 7 ∣ 245)
  rw [show upCount z = 41 from (upCount_register w).trans hw] at f
  change traffic z 7 + 7 * mom z 7 = 10045
  omega

variable {k t : ℕ}

private theorem readRepeated (w : ℕ → Bool) (hw : Word 245 w) (e : n = k*245)
    (hw' : weight 245 w = 41) (hm : mom (Defect.register 245 w) 5 = 827)
    (ht : 0 < t) (h : t.gcd 245 = 5) (j : (t-1).gcd 245 = 1) :
    readings (Defect.register n w) t = (k^2*16728,k^2*8364,k^2*8364,k^2*5910) := by
  have p := atBlock w hw' hm ht h j
  simp only [readings,Prod.mk.injEq] at p
  obtain ⟨a,b,c,d⟩ := p
  simp only [readings,traffic_repeat hw e,a,b,c,d]

/-- A whole family of common four-count records for distinct damaged words. -/
theorem same (e : n = k*245) (ht : 0 < t) (h : t.gcd 245 = 5) (j : (t-1).gcd 245 = 1) :
    readings (Defect.register n x) t = (k^2*16728,k^2*8364,k^2*8364,k^2*5910) ∧
    readings (Defect.register n y) t = (k^2*16728,k^2*8364,k^2*8364,k^2*5910) :=
  ⟨readRepeated x word_x e weight_x momFive_x ht h j,
    readRepeated y word_y e weight_y momFive_y ht h j⟩

/-- One more time separates these witnesses. -/
theorem different (e : n = k*245) :
    traffic (Defect.register n x) 7 = k^2*8358 ∧
    traffic (Defect.register n y) 7 = k^2*6482 := by
  have a := seventh x weight_x
  have b := seventh y weight_y
  rw [momSeven_x] at a
  rw [momSeven_y] at b
  rw [traffic_repeat word_x e,traffic_repeat word_y e]
  exact ⟨congrArg (k^2 * ·) (by omega),congrArg (k^2 * ·) (by omega)⟩

assert_kernel_only balance_gcd
assert_kernel_only same
assert_kernel_only different
end Collision
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
