import TetraStereo.Combinatorics.FourLawQPowers

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Multiplier
open Select
open scoped Classical
variable {n : ℕ} [NeZero n]

def bits (x : ZMod n → Bool) : R n := bundle (fun i => if x i then 1 else 0)
def hits (x : ZMod n → Bool) (g : ZMod n) := ∑ i, bits x i * bits x (i-g)

theorem shift_hits (x : ZMod n → Bool) (d : ZMod n) :
    hits x d = ∑ i, bits x i * bits x (i+d) := by
  unfold hits
  rw [← Equiv.sum_comp (Equiv.addRight d)]
  exact sum_congr rfl (fun i _ => by simp [mul_comm])

theorem correlation (x : ZMod n → Bool) (d : ZMod n) :
    signedPair x d 1 = 4 * hits x d - 4 * (∑ i, bits x i) + n := by
  have point (i : ZMod n) :
      (if x (i*1) then (1:ℤ) else -1) * (if x ((i+d)*1) then (1:ℤ) else -1) =
        4 * (bits x i * bits x (i+d)) - 2 * (bits x i + bits x (i+d)) + 1 := by
    simp only [mul_one,bits,bundle_at]
    split_ifs <;> norm_num
  have e : ∑ i, bits x (i+d) = ∑ i, bits x i := Equiv.sum_comp (Equiv.addRight d) _
  unfold signedPair
  simp_rw [point]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,e,shift_hits]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  ring

theorem flat_hits [Fact p.Prime] {x : ZMod p → Bool} (flat : Fold.Flat x)
    {g : ZMod p} (hg : g ≠ 0) : hits x g = hits x 1 := by
  let d := Units.mk0 g hg
  have e := flat d
  rw [← signed_read,← signed_read,Int.cast_inj,rescale x 1 d,rescale x 1 (1:Dir p),
    one_mul,one_mul] at e
  change signedPair x g 1 = signedPair x 1 1 at e
  rw [correlation,correlation] at e
  omega

theorem range_hits (x : ZMod n → Bool) :
    0 ≤ hits x 0 - hits x 1 ∧ 2 * (hits x 0 - hits x 1) ≤ (n:ℤ) := by
  let f := fun i => bits x i + bits x (i-1) - 2 * (bits x i * bits x (i-1))
  have pt (i : ZMod n) : 0 ≤ f i ∧ f i ≤ 1 := by
    simp only [f,bits,bundle_at]
    split_ifs <;> norm_num
  have sz : hits x 0 = ∑ i, bits x i := by
    refine sum_congr rfl fun i _ => ?_
    simp only [sub_zero,bits,bundle_at];split_ifs <;> norm_num
  have e : ∑ i, bits x (i-1) = ∑ i, bits x i := Equiv.sum_comp (Equiv.subRight 1) _
  have eq : ∑ i, f i = 2 * (hits x 0 - hits x 1) := by
    unfold f
    rw [sum_sub_distrib,sum_add_distrib,e,← mul_sum,sz]
    unfold hits
    ring
  have lo : 0 ≤ ∑ i, f i := sum_nonneg fun i _ => (pt i).1
  have hi : ∑ i, f i ≤ ∑ _ : ZMod n, (1:ℤ) := sum_le_sum fun i _ => (pt i).2
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at hi
  omega

assert_kernel_only correlation

end Multiplier
end Spectral

end Law

end
end TetraStereo.Four
