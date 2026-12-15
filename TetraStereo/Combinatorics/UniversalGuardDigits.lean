import TetraStereo.Combinatorics.UniversalGuardRadix

/-!
# A precision bound for simultaneous decimal critical points

The scaled length and reciprocal have the same parity. Their product
is a power of ten, so each contributes a factor of two. This reduces
the maximum absolute binary exponent by one.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge

def Grid (D : ℕ) (r : ℝ) := ∃ a : ℕ, r * (10:ℝ)^D = a

private theorem split_ten {d x w : ℕ} (prod : x * (x + 2*w) = 10^((d+1)+(d+1))) :
    ∃ a b : ℕ, a ≤ d+d ∧ b ≤ (d+1)+(d+1) ∧ x = 2*(2^a*5^b) := by
  have ev : Even x := by
    by_contra h
    have odd := Nat.not_even_iff_odd.mp h
    have bad := odd.mul ((show Even (2*w) from ⟨w,two_mul w⟩).odd_add odd)
    rw [prod] at bad
    exact bad.not_two_dvd_nat (dvd_pow (by decide : 2 ∣ 10) (by omega))
  obtain ⟨z,hz⟩ := ev
  rw [← two_mul] at hz
  have reduced : z * (z+w) = 2^(d+d)*5^((d+1)+(d+1)) := by
    apply mul_left_cancel₀ (by decide : (4:ℕ) ≠ 0)
    calc
      4 * (z * (z+w)) = x * (x + 2*w) := by rw [hz]; ring
      _ = 10^((d+1)+(d+1)) := prod
      _ = _ := by
        rw [show (10:ℕ) = 2*5 by decide,mul_pow,
          show d+1+(d+1) = 2+(d+d) by omega,pow_add (2:ℕ)]
        ring
  have div : z ∣ 2^(d+d)*5^((d+1)+(d+1)) := ⟨z+w,reduced.symm⟩
  obtain ⟨u,v,du,dv,e⟩ := exists_dvd_and_dvd_of_dvd_mul div
  obtain ⟨a,ha,ea⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  obtain ⟨b,hb,eb⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp dv
  exact ⟨a,b,ha,hb,by rw [hz,e,ea,eb]⟩

private theorem ratio {d a b : ℕ} {r : ℝ}
    (u : r * 10^(d+1) = 2*(2^a*5^b)) :
    r = (2:ℝ)^((a:ℤ)-d) / (5:ℝ)^((d:ℤ)+1-b) := by
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_sub₀ (by norm_num : (5:ℝ) ≠ 0),
    ← Nat.cast_succ,zpow_natCast,zpow_natCast,zpow_natCast,zpow_natCast]
  rw [show (10:ℝ) = 2*5 by norm_num,mul_pow,pow_succ (2:ℝ)] at u
  field_simp
  rw [Nat.succ_eq_add_one]
  linear_combination u/2

private theorem no_five {r : ℝ} {b : ℤ} (lo : 1/2 < r) (hi : r < 1)
    (e : r = 1 / (5:ℝ)^b) : False := by
  have pos : 0 < (5:ℝ)^b := by positivity
  rw [e,lt_div_iff₀ pos] at lo
  rw [e,div_lt_iff₀ pos] at hi
  rcases le_or_gt b 0 with h|h
  · linarith [zpow_le_one_of_nonpos₀ (by norm_num : (1:ℝ) ≤ 5) h]
  have h₁ : (5:ℝ)^(1:ℤ) ≤ 5^b := zpow_right_mono₀ (by norm_num : (1:ℝ) ≤ 5) (by omega)
  rw [zpow_one] at h₁
  linarith

theorem digits {D : ℕ} {r t : ℝ} (lo : 1/2 < r) (hi : r < 1)
    (hr : Grid D r) (ht : Grid D t) (e : r^2+2*t*r = 1) :
    ∃ A B : ℤ, 0 < A ∧ A < (D:ℤ) ∧
      (r = (2:ℝ)^A / (5:ℝ)^B ∨ r⁻¹ = (2:ℝ)^A / (5:ℝ)^B) := by
  obtain ⟨x,u⟩ := hr
  obtain ⟨w,v⟩ := ht
  cases D with
  | zero =>
    rw [pow_zero,mul_one] at u
    have small : x < 1 := by exact_mod_cast (show (x:ℝ) < 1 by linarith)
    rw [show x = 0 by omega,Nat.cast_zero] at u
    linarith
  | succ d =>
    have prod : x * (x+2*w) = 10^((d+1)+(d+1)) := by
      have key : (x:ℝ) * (x+2*w) = 10^((d+1)+(d+1)) := by
        rw [← u,← v,pow_add]
        linear_combination (10^(d+1)*10^(d+1))*e
      exact_mod_cast key
    obtain ⟨a,b,ha,_,hx⟩ := split_ten prod
    rw [hx] at u
    push_cast at u
    have z := ratio u
    rcases lt_trichotomy (a:ℤ) d with l|eq|g
    · refine ⟨-((a:ℤ)-d),-((d:ℤ)+1-b),by omega,by omega,Or.inr ?_⟩
      rw [z,zpow_neg,zpow_neg,inv_div,inv_div_inv]
    · rw [eq,sub_self,zpow_zero] at z
      exact False.elim (no_five lo hi z)
    exact ⟨(a:ℤ)-d,(d:ℤ)+1-b,by omega,by omega,Or.inl z⟩

assert_kernel_only digits
end TetraStereo.Combinatorics.Universal.Guard.Bridge
