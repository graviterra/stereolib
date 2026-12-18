import TetraStereo.Combinatorics.FourLawVDerivative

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

variable {i j : ZMod n}

theorem integrate (h : Swap x y i j) (m : ℕ) :
    (∑ k ∈ range m, (pairs x (k • (j-i)) - pairs y (k • (j-i)))) =
      raw (j - m • (j-i)) y - raw (i + m • (j-i)) x := by
  induction m with
  | zero => simp [raw,h.xi,h.yj]
  | succ m ih =>
    rw [sum_range_succ,ih,derivative h,succ_nsmul,gap,gap]
    ring

theorem bounded_prefix (h : Swap x y i j) (m : ℕ) :
    |∑ k ∈ range m, (pairs x (k • (j-i)) - pairs y (k • (j-i)))| ≤ 1 := by
  rw [integrate h]
  unfold raw
  split_ifs <;> norm_num

variable [Fact p.Prime] {v w : ZMod p → Bool} {a b : ZMod p}

theorem reflect (h : Swap v w a b) (eq : pairs v = pairs w) : v ∈ views w := by
  apply has_view.mpr
  refine ⟨a+b,-1,Or.inl ?_⟩
  funext z
  have sz : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m • (b-a) = z-a :=
    mem_multiples_of_prime_card (g' := z-a) sz
      (sub_ne_zero.mpr h.ne.symm)
  have e := integrate h m
  simp only [eq,sub_self,sum_const_zero,hm,show b-(z-a) = a+b-z by abel,
    show a+(z-a)=z by abel] at e
  change v z = w (a+b+z*(-1))
  rw [mul_neg_one,← sub_eq_add_neg]
  cases ev : v z <;> cases ew : w (a+b-z) <;> first | rfl | norm_num [raw,ev,ew] at e

assert_kernel_only integrate
assert_kernel_only bounded_prefix
assert_kernel_only reflect

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
