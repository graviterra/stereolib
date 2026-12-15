import TetraStereo.Combinatorics.UniversalGuardRadix

/-! # No finite binary input can see this part of the curve -/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge

theorem prime_gap {p : ℕ} (hp : p.Prime) {r : ℝ} (lo : 1 < r*p) (hi : r < 1)
    (hr : FiniteAt p r) (hi' : FiniteAt p r⁻¹) : False := by
  have pos : 0 < r := pos_of_mul_pos_left (by linarith : 0 < r*p) (by positivity)
  obtain ⟨i,a,h⟩ := hr
  obtain ⟨j,c,g⟩ := hi'
  have e : (p:ℝ)^(i+j) = a * (c:ℝ) := by
    rw [← h,← g,mul_mul_mul_comm,mul_inv_cancel₀ pos.ne',one_mul,pow_add]
  have dv : a ∣ p^(i+j) := ⟨c,by exact_mod_cast e⟩
  obtain ⟨k,_,u⟩ := (Nat.dvd_prime_pow hp).mp dv
  rw [u,Nat.cast_pow] at h
  have one : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have pp : 0 < (p:ℝ) := by linarith
  have lt : (p:ℝ)^k < p^i := h ▸ mul_lt_of_lt_one_left (by positivity) hi
  have ki : k < i := lt_of_not_ge fun b => lt.not_ge (pow_le_pow_right₀ one b)
  have m := pow_le_pow_right₀ one (show k+1 ≤ i from ki)
  rw [pow_succ,← h,mul_right_comm] at m
  linarith only [mul_lt_mul_of_pos_right lo (pow_pos pp i),m]

theorem prime_misses {p : ℕ} (hp : p.Prime) {r t : ℝ} (lo : 1 < r*p) (hi : r < 1)
    (hr : FiniteAt p r) (ht : FiniteAt p t) : r^2+2*t*r ≠ 1 := by
  have pos : 0 < r := pos_of_mul_pos_left (by linarith : 0 < r*p) (by positivity)
  exact fun e => prime_gap hp lo hi hr (reciprocal pos hr ht e)

theorem dyadic_misses {r t : ℝ} (lo : 1/2 < r) (hi : r < 1)
    (hr : FiniteAt 2 r) (ht : FiniteAt 2 t) : r^2+2*t*r ≠ 1 :=
  prime_misses Nat.prime_two (by norm_num; linarith) hi hr ht

theorem prime_power_misses {p k : ℕ} (hp : p.Prime) {r t : ℝ} (lo : 1/2 < r)
    (hi : r < 1) (hr : FiniteAt (p^k) r) (ht : FiniteAt (p^k) t) :
    r^2+2*t*r ≠ 1 := by
  have cast (x : ℝ) (hx : FiniteAt (p^k) x) : FiniteAt p x := by
    obtain ⟨i,a,h⟩ := hx
    exact ⟨k*i,a,by rwa [pow_mul,← Nat.cast_pow]⟩
  have g : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply prime_misses hp _ hi (cast _ hr) (cast _ ht)
  nlinarith

assert_kernel_only prime_gap
assert_kernel_only prime_misses
assert_kernel_only prime_power_misses
assert_kernel_only dyadic_misses
end TetraStereo.Combinatorics.Universal.Guard.Bridge
