import TetraStereo.Combinatorics.FourLawUResults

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

abbrev copies (x : Word n) := freq univ (place x) x

/-- Credit every affine map that fixes the marked set, and charge
losses only at intersections with at least two marks. -/
theorem two_point (v : Word p) (k : ℕ) (e : (ones v).card = k)
    (a d c t bonus : ℝ)
    (low : ∀ m : ℕ, m ≤ k → -(t*((m:ℝ)*(m-1))) ≤ gain a d c k m)
    (peak : -(t*((k:ℝ)*(k-1))) + bonus ≤ gain a d c k k)
    (ok : t * ((k:ℝ)*((k:ℝ)-1))^2 < copies v * bonus) : Wins v := by
  by_contra bad
  have eq : wt v = (k:ℝ) := by rw [wt_card,e]
  have lower (m : Mount p) :
      -(t * (meet v (place v m) * (meet v (place v m)-1))) +
      (if place v m=v then bonus else 0) ≤ benefit a d c v (place v m) := by
    change _ ≤ meet v (place v m) * (poly a d c (missing v (place v m))^2 *
      (1-missing v (place v m)))
    rw [distance_meet,eq]
    by_cases h : place v m = v
    · rw [if_pos h,h,meet_self,eq]
      exact peak
    rw [if_neg h,add_zero,meet_card]
    exact low _ ((card_le_card inter_subset_left).trans_eq e)
  have le := (sum_le_sum (s := univ) fun m _ => lower m).trans (average bad a d c)
  rw [sum_add_distrib,sum_neg_distrib,← mul_sum,second_moment,eq,← sum_filter,
    sum_const,nsmul_eq_mul] at le
  have a : -(t * ((k:ℝ)*((k:ℝ)-1))^2) + copies v * bonus ≤ 0 := le
  linarith

theorem five_everywhere (v : Word p) (e : (ones v).card = 5) : Wins v := by
  refine two_point v 5 e 2 (-13) 20 2 2040 ?_ ?_ ?_
  · intro m hm;interval_cases m <;> norm_num [gain,poly]
  · norm_num [gain,poly]
  · have h : 1 ≤ (copies v : ℝ) := by
      exact_mod_cast (show 1 ≤ copies v from (hits _ _ _).mpr
        (mem_image.mpr ⟨(1,0),mem_univ _,by funext i;simp [place,step]⟩))
    norm_num
    linarith

theorem six_symmetric (v : Word p) (e : (ones v).card = 6) (h : 2 ≤ copies v) : Wins v := by
  refine two_point v 6 e 1 (-8) 15 3 1440 ?_ ?_ ?_
  · intro m hm;interval_cases m <;> norm_num [gain,poly]
  · norm_num [gain,poly]
  · have g : 2 ≤ (copies v:ℝ) := by exact_mod_cast h
    norm_num
    linarith

theorem seven_symmetric (v : Word p) (e : (ones v).card = 7) (h : 5 ≤ copies v) : Wins v := by
  refine two_point v 7 e 2 (-19) 42 36 13860 ?_ ?_ ?_
  · intro m hm;interval_cases m <;> norm_num [gain,poly]
  · norm_num [gain,poly]
  · have g : 5 ≤ (copies v:ℝ) := by exact_mod_cast h
    norm_num
    linarith

assert_kernel_only two_point
assert_kernel_only five_everywhere
assert_kernel_only six_symmetric
assert_kernel_only seven_symmetric
#print axioms five_everywhere

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
