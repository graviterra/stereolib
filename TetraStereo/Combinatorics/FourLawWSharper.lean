import TetraStereo.Combinatorics.FourLawWSlope

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

variable {s : ℕ} {F : Fin s → Scalar n}

theorem tradeoff (bad : ¬ Wins x) (K : Projector x)
    (o : ∀ i, Order raw 1 (F i)) (h : Ortho x F) (a : ℝ) :
    (∑ b ∈ blocks x, scoreAt x b (K.P b)) + 2*a*s +
      a^2*((s:ℝ) - uncertainty x F) ≤ 0 := by
  have low (b) : Order raw 1 (kernel F b) :=
    Order.sum' _ (f := fun i z => F i b * F i z) fun i => (Order.const _).mul (o i)
  have e := sum_nonpos (s := blocks x) fun b hb => row_slope K bad hb (low b) a
  have c : ∑ b ∈ blocks x, scoreAt x b (kernel F b) = (s:ℝ) - uncertainty x F :=
    score h
  rwa [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,trace h,c] at e

/-- An arbitrary orthonormal linear family contributes to the
certificate even when the original rank inequality is inconclusive. -/
theorem stronger (bad : ¬ Wins x) (o : ∀ i, Order raw 1 (F i))
    (h : Ortho x F) (a u : ℝ) :
    (capacity x : ℝ) + (2*a + a^2*(1-spread x u)) * s ≤
      spread x u * ((blocks x).card - (capacity x : ℝ)) := by
  obtain ⟨K⟩ := exists_projector x
  have e := tradeoff bad K o h a
  have l := mul_le_mul_of_nonneg_left (linear_floor h u) (sq_nonneg a)
  have c : ∑ b ∈ blocks x, scoreAt x b (kernel F b) = (s:ℝ) - uncertainty x F :=
    score h
  rw [c] at l
  linarith only [e,l,rank_floor K u]

theorem stronger_test (o : ∀ i, Order raw 1 (F i))
    (h : Ortho x F) (u : ℝ) (pos : 1 < spread x u)
    (test : spread x u * ((blocks x).card - (capacity x : ℝ)) <
      (capacity x : ℝ) + s / (spread x u - 1)) : Wins x := by
  by_contra bad
  have ne : spread x u - 1 ≠ 0 := (sub_pos.mpr pos).ne'
  have e := stronger bad o h (1/(spread x u-1)) u
  have id : (2 * (1 / (spread x u - 1)) +
      (1 / (spread x u - 1)) ^ 2 * (1 - spread x u)) * s = s / (spread x u - 1) := by
    field_simp
    ring
  rw [id] at e
  exact test.not_ge e

theorem one_linear (ne : (blocks x).Nonempty) :
    ∃ F : Fin 1 → Scalar n, (∀ i, Order raw 1 (F i)) ∧ Ortho x F := by
  let a := Real.sqrt (blocks x).card
  have hn : 0 < ((blocks x).card:ℝ) := by exact_mod_cast card_pos.mpr ne
  refine ⟨fun _ _ => 1/a,fun _ => (Order.const _).raise (by decide),?_⟩
  intro i j
  rw [if_pos (Subsingleton.elim i j),sum_const,nsmul_eq_mul,div_mul_div_comm,
      one_mul,show a * a = (blocks x).card from Real.mul_self_sqrt hn.le]
  exact mul_one_div_cancel hn.ne'

/-- In particular equality in the old rank test always suffices
for a nonempty rooted family. -/
theorem inclusive (ne : (blocks x).Nonempty) (u : ℝ)
    (test : spread x u * ((blocks x).card - (capacity x : ℝ)) ≤ capacity x) : Wins x := by
  obtain ⟨F,o,h⟩ := one_linear ne
  by_contra bad
  rcases lt_or_ge 1 (spread x u) with pos|small
  · apply bad (stronger_test o h u pos (test.trans_lt ?_))
    exact lt_add_of_pos_right _ (div_pos (by norm_num) (sub_pos.mpr pos))
  have q := stronger bad o h 1 u
  norm_num at q
  linarith

assert_kernel_only tradeoff
assert_kernel_only stronger_test
assert_kernel_only inclusive
#print axioms stronger_test

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
