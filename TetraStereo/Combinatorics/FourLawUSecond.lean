import TetraStereo.Combinatorics.FourLawUPair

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

theorem factorial (v : Word p) (i : ZMod p) (hi : i ∈ ones v) :
    ∑ m, raw i (place v m) * (meet v (place v m) - 1) =
      (wt v - 1) * (wt v * (wt v - 1)) := by
  have e (m) : raw i (place v m) * (meet v (place v m) - 1) =
      ∑ j ∈ (ones v).erase i, raw i (place v m) * raw j (place v m) := by
    rw [← mul_sum,meet_sum,← add_sum_erase _ _ hi,mul_sub,mul_add,square_raw,mul_one]
    ring
  simp_rw [e]
  rw [sum_comm]
  have t := sum_congr (s₁ := (ones v).erase i) (s₂ := (ones v).erase i) rfl
    (fun j hj => pair v i j (mem_erase.mp hj).1)
  have pos := card_pos.mpr (show (ones v).Nonempty from ⟨i,hi⟩)
  rw [t,sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub pos,Nat.cast_one,wt_card]

theorem second_moment (v : Word p) :
    ∑ m, meet v (place v m) * (meet v (place v m) - 1) =
      (wt v * (wt v - 1)) ^ 2 := by
  have e (m) : meet v (place v m) * (meet v (place v m) - 1) =
      ∑ i ∈ ones v, raw i (place v m) * (meet v (place v m) - 1) := by
    rw [← sum_mul,← meet_sum]
  simp_rw [e]
  rw [sum_comm,sum_congr rfl (fun i hi => factorial v i hi),sum_const,nsmul_eq_mul,wt_card]
  ring

assert_kernel_only second_moment

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
