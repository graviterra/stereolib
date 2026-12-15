import TetraStereo.Combinatorics.UniversalGaugeProbe
import Mathlib.Data.Nat.Prime.Basic

/-!
# Recover the whole path-size histogram from the multiplicity

A path of size j+1 contributes q(j+1)=2^j P(j+3). The hypothesis
Fresh m is the part of the primitive-divisor theorem required up to
size m. Small explicit witnesses subsequently discharge it for m=9.
Equality of two products forces equality at the largest size first,
since an odd prime of that factor cannot divide any earlier term.
The proof allows different powers of two in the two encodings.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Spectrum

def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i+2 => 2*pell (i+1) + pell i

def q : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | i+2 => 4*(q (i+1)+q i)

theorem scaled (i : ℕ) : 2*q i = 2^i * pell (i+2) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | i+2 =>
    rw [q,pell,pow_succ,pow_succ]
    have left := scaled (i+1)
    rw [pow_succ] at left
    linear_combination 4*left + 4*scaled i

theorem path_pell (j : ℕ) : q (j+1) = 2^j * pell (j+3) := by
  have h := scaled (j+1)
  rw [pow_succ] at h
  change 2*q (j+1) = 2^j * 2 * pell (j+3) at h
  linarith

theorem q_pos (j : ℕ) : 0 < q j := by
  match j with
  | 0 => exact Nat.zero_lt_one
  | 1 => exact (by decide : 0 < 5)
  | i+2 => rw [q]; have := q_pos i; omega

def Fresh (m : ℕ) :=
  ∀ j < m, ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 2 ∧ p ∣ pell (j+3) ∧ ∀ i < j, ¬ p ∣ pell (i+3)

/-- The count with m available sizes and h j components of size j+1. -/
def code (a : ℕ) (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2^a
  | j+1 => code a h j * q (j+1) ^ h j

variable {A B x p m a b : ℕ} {h g : ℕ → ℕ}

theorem avoids (prime : p.Prime) (odd : ¬ p ∣ 2) (prior : ∀ i < m, ¬ p ∣ pell (i+3))
    (a : ℕ) (h : ℕ → ℕ) : ¬ p ∣ code a h m := by
  induction m with
  | zero => exact fun e => odd (prime.dvd_of_dvd_pow e)
  | succ j ih =>
    rw [code,path_pell]
    apply prime.not_dvd_mul (ih (fun i hi => prior i (by omega)))
    intro e
    exact prime.not_dvd_mul (fun k => odd (prime.dvd_of_dvd_pow k))
      (prior j (by omega)) (prime.dvd_of_dvd_pow e)

theorem strip (pos : 0 < x) (d : p ∣ x) (noA : ¬ p ∣ A) (noB : ¬ p ∣ B)
    (eq : A*x^a = B*x^b) : A = B ∧ a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using eq
    | succ b =>
      rw [pow_zero,mul_one,pow_succ,← mul_assoc] at eq
      exact (noA (eq.symm ▸ dvd_mul_of_dvd_right d (B*x^b))).elim
  | succ a ih =>
    cases b with
    | zero =>
      rw [pow_zero,mul_one,pow_succ,← mul_assoc] at eq
      exact (noB (eq ▸ dvd_mul_of_dvd_right d (A*x^a))).elim
    | succ b =>
      rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc] at eq
      exact (ih (Nat.eq_of_mul_eq_mul_right pos eq)).imp_right (congrArg Nat.succ)

theorem recover (fresh : Fresh m) (eq : code a h m = code b g m) :
    a = b ∧ ∀ i < m, h i = g i := by
  induction m with
  | zero =>
    rw [code,code] at eq
    exact ⟨(pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective eq,by simp⟩
  | succ j ih =>
    obtain ⟨prime,hp,odd,d,prior⟩ := fresh j (by omega)
    have factor : prime ∣ q (j+1) := by rw [path_pell]; exact dvd_mul_of_dvd_right d _
    obtain ⟨small,top⟩ := strip (q_pos _) factor (avoids hp odd prior a h) (avoids hp odd prior b g) eq
    obtain ⟨same,rest⟩ := ih (fun i e => fresh i (by omega)) small
    exact ⟨same,fun i e => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e)).elim
      (rest i) (fun t => t.symm ▸ top)⟩

assert_kernel_only scaled
assert_kernel_only path_pell
assert_kernel_only q_pos
assert_kernel_only avoids
assert_kernel_only strip
assert_kernel_only recover

end TetraStereo.Combinatorics.UniversalStereo.Gauge.Spectrum
