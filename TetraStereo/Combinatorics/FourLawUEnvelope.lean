import TetraStereo.Combinatorics.FourLawUSecond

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

def gain (a d c : ℝ) (k m : ℝ) := m * (poly a d c (k-m)^2 * (1-(k-m)))
def floorQ (u w t m : ℝ) := u + w*m + t*(m*(m-1))

theorem floor_sum (v : Word p) (u w t : ℝ) :
    (∑ m, floorQ u w t (meet v (place v m))) =
      ((p-1:ℕ):ℝ) * p * u + w * (((p-1:ℕ):ℝ) * wt v ^ 2) +
      t * (wt v * (wt v-1)) ^ 2 := by
  have e : ∑ m, meet v (place v m) = ((p-1:ℕ):ℝ) * wt v ^ 2 := first_moment v
  simp only [floorQ,sum_add_distrib,← mul_sum,e,second_moment,sum_const,
    nsmul_eq_mul,card_univ,Mount,Fintype.card_prod,Dir,Fintype.card_units,
    ZMod.card,Nat.cast_mul]

/-- A scalar certificate. Below full intersection we need only a quadratic
lower bound. The identity presentation contributes a known extra amount. -/
theorem certificate (v : Word p) (k : ℕ) (e : (ones v).card = k)
    (a d c u w t bonus : ℝ)
    (low : ∀ m : ℕ, m ≤ k → floorQ u w t m ≤ gain a d c k m)
    (peak : floorQ u w t k + bonus ≤ gain a d c k k)
    (ok : 0 < ((p-1:ℕ):ℝ) * p * u + w * (((p-1:ℕ):ℝ) * (k:ℝ)^2) +
      t * ((k:ℝ)*((k:ℝ)-1))^2 + bonus) : Wins v := by
  by_contra bad
  let id0 : Mount p := (1,0)
  have eq : wt v = (k:ℝ) := by rw [wt_card,e]
  have lower (m : Mount p) :
      floorQ u w t (meet v (place v m)) + (if m=id0 then bonus else 0) ≤
        benefit a d c v (place v m) := by
    change _ ≤ meet v (place v m) * (poly a d c (missing v (place v m))^2 *
      (1-missing v (place v m)))
    rw [distance_meet,eq]
    by_cases h : m = id0
    · rw [if_pos h,h,show place v id0 = v by funext i;simp [place,id0,step],meet_self,eq]
      exact peak
    rw [if_neg h,add_zero,meet_card]
    exact low _ ((card_le_card inter_subset_left).trans_eq e)
  have le := (sum_le_sum (s := univ) fun m _ => lower m).trans (average bad a d c)
  rw [sum_add_distrib,floor_sum,sum_ite_eq',if_pos (mem_univ _),eq] at le
  exact ok.not_ge le

assert_kernel_only certificate

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
