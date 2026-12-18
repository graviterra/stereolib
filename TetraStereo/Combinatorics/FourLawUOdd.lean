import TetraStereo.Combinatorics.FourLawUMeasure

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

def bias (n k : ℕ) : ℚ := 2*(k:ℚ)-n

def readSigns (D : Data n) (k : ℕ) (L : List (ZMod n)) : ℚ :=
  if Even L.length then evenRead D L
  else (∑ i, evenRead D (i::L)) / bias n k

theorem spin_total (x : Word n) :
    ∑ i, spin (x i) = (bias n (ones x).card : ℝ) := by
  have e (i) : spin (x i) = 2*raw i x - 1 := by cases h : x i <;> norm_num [raw,spin,h]
  simp only [e,sum_sub_distrib,← mul_sum,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,mul_one,bias]
  push_cast
  rw [← wt,wt_card]

theorem moment_succ (x : Word n) (L : List (ZMod n)) :
    ∑ i, total (product (i::L)) x =
      (bias n (ones x).card : ℝ) * total (product L) x := by
  unfold total
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [cons_prod,← sum_mul]
  have e : ∑ i, spin (place x m i) = ∑ i, spin (x i) :=
    Equiv.sum_comp (gridPerm m.2 m.1) (fun i => spin (x i))
  rw [e,spin_total]

theorem nz_bias (odd : Odd n) (x : Word n) : (bias n (ones x).card : ℝ) ≠ 0 := by
  unfold bias
  push_cast
  have h := no_tie odd x
  rw [wt_flip,wt_card] at h
  intro g
  exact h (by linarith)

variable [Fact p.Prime] {v : Word p}

theorem signs_read (hp : Odd p) (L : List (ZMod p)) (le : L.length ≤ 6) :
    (readSigns (parityCounts 6 v) (ones v).card L : ℝ) = total (product L) v := by
  rw [readSigns]
  split
  · next ev => exact measure_even L le ev
  · next ne =>
    have e : Even (L.length+1) := by rw [Nat.even_iff] at *;omega
    have lt : L.length+1 ≤ 6 := by rw [Nat.even_iff] at ne;omega
    rw [Rat.cast_div,Rat.cast_sum,div_eq_iff (nz_bias hp v),mul_comm,← moment_succ]
    exact sum_congr rfl fun i _ => measure_even (i::L) lt e

assert_kernel_only signs_read

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
