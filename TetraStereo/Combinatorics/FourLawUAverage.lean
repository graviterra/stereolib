import TetraStereo.Combinatorics.FourLawUReroot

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

theorem meet_sum (x z : Word n) : meet x z = ∑ i ∈ ones x, raw i z := by
  rw [meet,ones,sum_filter]
  exact sum_congr rfl fun i _ => by cases a : x i <;> simp [raw,a]

theorem meet_card (x z : Word n) : meet x z = ((ones x ∩ ones z).card : ℝ) := by
  rw [meet_sum]
  have h : ones x ∩ ones z = (ones x).filter fun i => z i = true := by ext; simp [ones]
  rw [h,← sum_boole]
  rfl

theorem meet_self (x : Word n) : meet x x = wt x := by rw [meet_card,inter_self,wt_card]

def benefit (a d c : ℝ) (x z : Word n) := meet x z * margin x (fit a d c x) z

theorem average (bad : ¬ Wins x) (a d c : ℝ) :
    total (benefit a d c x) x ≤ 0 := by
  have h : ∑ i ∈ ones x, total (fun z => raw i z * margin x (fit a d c x) z) x ≤ 0 :=
    sum_nonpos (fun i hi => at_mark bad i (mem_filter.mp hi).2 a d c)
  unfold total at *
  rw [sum_comm] at h
  simpa only [benefit,meet_sum,sum_mul] using h

variable [Fact p.Prime] {v : Word p}

theorem one_site (v : Word p) (i : ZMod p) :
    total (raw i) v = ((p-1:ℕ):ℝ)*wt v := by
  have h (d : Dir p) : ∑ a, raw i (place v (d,a)) = wt v :=
    Equiv.sum_comp (Equiv.addRight (i*d.val)) (fun j => raw j v)
  rw [total,Fintype.sum_prod_type]
  simp only [h,sum_const,nsmul_eq_mul,card_univ,Dir,Fintype.card_units,ZMod.card]

theorem first_moment (v : Word p) :
    total (meet v) v = ((p-1:ℕ):ℝ) * wt v ^ 2 := by
  unfold total
  simp_rw [meet_sum]
  rw [sum_comm]
  have e (i : ZMod p) : ∑ m, raw i (place v m) = ((p-1:ℕ):ℝ)*wt v := one_site v i
  simp only [e,sum_const,nsmul_eq_mul,wt_card]
  ring

assert_kernel_only average
assert_kernel_only first_moment

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
