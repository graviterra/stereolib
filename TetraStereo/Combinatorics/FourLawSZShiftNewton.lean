import TetraStereo.Combinatorics.FourLawSZShiftScalar
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {K : Type*} [Field K]

def S (X : Finset K) (n : ℕ) : K := ∑ a ∈ X, a^n

theorem evalue (X : Finset K) (n : ℕ) :
    MvPolynomial.aeval (fun x : X => (x : K)) (MvPolynomial.esymm X K n) =
      X.val.esymm n := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, univ_eq_attach]
  rw [show X.attach.val.map (fun x : X => (x : K)) = X.val from X.val.attach_map_val]

theorem newton (X : Finset K) (n : ℕ) :
    n * X.val.esymm n = (-1:K)^(n+1) *
      ∑ a ∈ antidiagonal n with a.1 < n, (-1:K)^a.1 * X.val.esymm a.1 * S X a.2 := by
  have h := congrArg (MvPolynomial.aeval (fun x : X => (x : K)))
    (MvPolynomial.mul_esymm_eq_sum X K n)
  have ps (i : ℕ) : MvPolynomial.aeval (fun x : X => (x : K)) (MvPolynomial.psum X K i) = S X i := by
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X, univ_eq_attach]
    exact sum_attach X (fun x : K => x^i)
  simpa only [map_mul, map_pow, map_natCast, map_neg, map_one, map_sum, evalue, ps] using h

theorem e_zero (X : Finset K) : X.val.esymm 0 = 1 := by
  rw [← evalue, MvPolynomial.esymm_zero, map_one]

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_sums {X Y : Finset (ZMod p)}
    (size : X.card = Y.card) (small : X.card < p)
    (same : ∀ i ≤ X.card, S X i = S Y i) : X = Y := by
  have es (i : ℕ) (hi : i ≤ X.card) : X.val.esymm i = Y.val.esymm i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases iz : i = 0
      · rw [iz, e_zero, e_zero]
      have ni : (i : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro bad
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero iz) bad
        omega
      apply mul_left_cancel₀ ni
      rw [newton, newton]
      apply congrArg (_ * ·)
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      rw [mem_antidiagonal] at h1
      rw [ih _ h2 (by omega), same a.2 (by omega)]
  have product : (∏ a ∈ X, (Polynomial.X + Polynomial.C a)) =
      ∏ a ∈ Y, (Polynomial.X + Polynomial.C a) := by
    rw [Finset.prod, Finset.prod, Multiset.prod_X_add_C_eq_sum_esymm,
        Multiset.prod_X_add_C_eq_sum_esymm, ← Finset.card_def, ← Finset.card_def, ← size]
    refine sum_congr rfl fun i hi => ?_
    rw [es i (Nat.le_of_lt_succ (mem_range.mp hi))]
  ext x
  have h := congrArg (Polynomial.evalRingHom (-x)) product
  simp only [map_prod, map_add, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    Polynomial.eval_C] at h
  have z : (∏ a ∈ X, (-x+a)) = 0 ↔ (∏ a ∈ Y, (-x+a)) = 0 := by rw [h]
  simpa [prod_eq_zero_iff, neg_add_eq_zero] using z

assert_kernel_only eq_of_sums

theorem S_zero (X : Finset K) : S X 0 = (X.card : K) := by simp [S]

theorem split_power (X : Finset K) (n : ℕ) :
    B X (n+1) + C X n = 2 *
      ∑ i ∈ range (n+1), S X (i+1) * ((-1:K)^(n-i) * S X (n-i)) * n.choose i := by
  unfold B C S
  rw [show (∑ i ∈ range (n+1),
      (∑ a ∈ X, a^(i+1)) * ((-1:K)^(n-i) * ∑ c ∈ X, c^(n-i)) * n.choose i) =
      ∑ a ∈ X, ∑ c ∈ X, a*(a-c)^n by
    simp only [mul_sum, sum_mul]
    rw [sum_comm, sum_comm (s := X) (t := X) (f := fun a c => a*(a-c)^n)]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, add_pow, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [neg_pow c]
    ring]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  ring

theorem eq_of_C {X Y : Finset (ZMod p)}
    (two : (2 : ZMod p) ≠ 0) (size : X.card = Y.card)
    (small : X.card < p) (nz : (X.card : ZMod p) ≠ 0)
    (pairs : B X = B Y) (same : ∀ n < X.card, C X n = C Y n) : X = Y := by
  apply eq_of_sums size small
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [S_zero, S_zero, size]
    | succ m =>
      have h := split_power X m
      rw [pairs, same _ hn, split_power] at h
      have q := mul_left_cancel₀ two h
      rw [sum_range_succ, sum_range_succ] at q
      have pre : (∑ i ∈ range m, S Y (i+1) * ((-1:ZMod p)^(m-i) * S Y (m-i)) * m.choose i) =
          ∑ i ∈ range m, S X (i+1) * ((-1:ZMod p)^(m-i) * S X (m-i)) * m.choose i := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [ih (i+1) (by omega) (by omega), ih (m-i) (by omega) (by omega)]
      rw [pre] at q
      have f := add_left_cancel q
      simp only [Nat.sub_self, S_zero, ← size, pow_zero, one_mul, Nat.choose_self,
        Nat.cast_one, mul_one] at f
      exact (mul_right_cancel₀ nz f).symm

assert_kernel_only eq_of_C

end
end TetraStereo.Four.Midpoint
