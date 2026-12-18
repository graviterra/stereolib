import TetraStereo.Combinatorics.FourLawVOrder

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}

def spread (x : ZMod n → Bool) (t : ℝ) :=
  (wt x - 1) * (1 - 2*t) + ((n : ℝ) - 1) * t^2

variable {b z : ZMod n → Bool}
theorem unroot (hb : b ∈ blocks x) :
    ∑ i ∈ univ.erase (0 : ZMod n), raw i b = wt x - 1 := by
  have e := block_wt hb
  rw [wt,← add_sum_erase _ _ (mem_univ 0)] at e
  rw [show raw 0 b = 1 by simp [raw,(blocks_spec.mp hb).2]] at e
  linarith

theorem misses (b : ZMod n → Bool) (hz : z ∈ blocks x) :
    missing b z = ∑ i ∈ univ.erase (0:ZMod n), raw i b * (1 - raw i z) := by
  unfold missing ones
  rw [sum_filter]
  have e (i) : (if b i = true then 1-raw i z else 0) = raw i b * (1 - raw i z) := by
    cases h : b i <;> simp [raw,h]
  simp_rw [e]
  rw [← add_sum_erase _ _ (mem_univ (0:ZMod n))]
  simp only [show raw 0 z = 1 by simp [raw,(blocks_spec.mp hz).2],sub_self,mul_zero,zero_add]

theorem distance (hb : b ∈ blocks x) (hz : z ∈ blocks x) (t : ℝ) :
    missing b z + (∑ i ∈ univ.erase (0:ZMod n), (raw i b - t) * (raw i z - t)) =
      spread x t := by
  rw [misses b hz,← sum_add_distrib]
  have e (i) : raw i b * (1 - raw i z) + (raw i b - t) * (raw i z - t) =
      raw i b * (1 - t) - raw i z * t + t^2 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul,unroot hb,unroot hz,sum_const,
    card_erase_of_mem (mem_univ (0 : ZMod n)),card_univ,ZMod.card,nsmul_eq_mul]
  rw [Nat.cast_sub (NeZero.one_le : 1 ≤ n),Nat.cast_one,spread]
  ring

theorem half (x : ZMod n → Bool) : spread x (1/2) = ((n : ℝ) - 1) / 4 := by
  unfold spread
  ring

assert_kernel_only distance

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
