import TetraStereo.Combinatorics.UniversalRecoverTraffic
import TetraStereo.Combinatorics.UniversalRecoverDefectBridge
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.GCD.Basic

/-!
# A single pooled count reveals the reduced density denominator

The count is over all ordered pairs. Dividing by two before taking the
gcd is essential at even periods. No choice of origin or direction and no
knowledge of which sites make up the minority are required by the decoder.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic

open Finset
variable {n p q : ℕ} [NeZero n] {x y : ℕ → Bool}

def upCount (w : ZMod n → Bool) := (univ.filter fun i => w i = true).card

theorem count_pairs (w : ZMod n → Bool) :
    traffic w 1 = 2 * (upCount w * (n - upCount w)) := by
  let A (b : Bool) : ℕ := if b = true then 1 else 0
  let B (b : Bool) : ℕ := if b = false then 1 else 0
  have ab (a b : Bool) :
      (if a ≠ b then 1 else 0) = A a * B b + B a * A b := by
    cases a <;> cases b <;> decide
  have a : ∑ i, A (w i) = upCount w := by simp only [A,← card_filter,upCount]
  have b : ∑ i, B (w i) = n - upCount w := by
    have e := card_filter_add_card_filter_not (s := univ) (fun i => w i = true)
    simp only [Bool.not_eq_true,card_univ,ZMod.card] at e
    simp only [B,← card_filter,upCount]
    omega
  have tr (i : ZMod n) : (∑ d, if w i ≠ w (i+d) then 1 else 0) =
      ∑ j, if w i ≠ w j then 1 else 0 :=
    Equiv.sum_comp (Equiv.addLeft i) (fun j => if w i ≠ w j then 1 else 0)
  rw [traffic_one,spread,sum_comm]
  simp only [Nat.cast_one,one_mul,tr]
  simp only [ab,sum_add_distrib,← mul_sum,← sum_mul,a,b]
  rw [Nat.mul_comm (n - upCount w),Nat.two_mul]

theorem upCount_register (x : ℕ → Bool) : upCount (Defect.register n x) = weight n x := by
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · exact fun i hi => mem_filter.mpr ⟨mem_range.mpr i.val_lt,(mem_filter.mp hi).2⟩
  · intro i _ j _ e
    simpa using congrArg (fun k : ℕ => (k : ZMod n)) e
  intro i hi
  obtain ⟨r,b⟩ := mem_filter.mp hi
  have e : (i : ZMod n).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp r)]
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa [Defect.register,e]⟩,e⟩

theorem weight_repeat (hx : Word p x) (t : ℕ) : weight (t*p) x = t * weight p x := by
  simp only [weight,← Nat.count_eq_card_filter_range]
  induction t with
  | zero => simp
  | succ t ih => simp only [Nat.succ_mul,Nat.count_add',hx.shift dvd_rfl,ih]

/-- An integer decoder using only the ring size and the first count. -/
def densityLabel (n T : ℕ) := Nat.sqrt (n^2 / Nat.gcd (n^2) (T/2))

private theorem density_arithmetic {t k : ℕ} (pos : 0 < t) (le : k ≤ p)
    (cop : p.Coprime k) :
    densityLabel (t*p) (2 * (t*k * (t*p-t*k))) = p := by
  have c : (p^2).gcd (k*(p-k)) = 1 := by
    exact (Nat.coprime_mul_iff_right.mpr
      ⟨cop,(Nat.coprime_self_sub_right le).mpr cop⟩).pow_left 2
  have sqpos : 0 < t^2 := pow_pos pos _
  rw [densityLabel,Nat.mul_div_cancel_left _ (by decide : 0 < 2),← Nat.mul_sub_left_distrib,
    Nat.mul_mul_mul_comm t k t (p-k),← pow_two, mul_pow,Nat.gcd_mul_left,c,mul_one,
    Nat.mul_div_cancel_left _ sqpos,Nat.sqrt_eq']

/-- For an arbitrary coloring the result is exactly the reduced
denominator of its fraction of up sites. This can be strictly smaller
than its fundamental period. -/
theorem density_denominator (w : ZMod n → Bool) :
    densityLabel n (traffic w 1) = n / Nat.gcd n (upCount w) := by
  have le : upCount w ≤ n := by
    simpa only [card_univ,ZMod.card] using
      (card_filter_le univ (fun i => w i = true))
  have pos := Nat.gcd_pos_of_pos_left (upCount w) (NeZero.pos n)
  have e := density_arithmetic pos (Nat.div_le_div_right le)
    (Nat.coprime_div_gcd_div_gcd pos)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n (upCount w)),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right n (upCount w))] at e
  rwa [count_pairs]

/-- Any period with a coprime block weight is recoverable from this
single integer. This includes composite periods satisfying the condition. -/
theorem density_coprime (div : p ∣ n) (hx : Word p x) (cop : p.Coprime (weight p x)) :
    densityLabel n (traffic (Defect.register n x) 1) = p := by
  rw [count_pairs,upCount_register]
  have pn : n / p * p = n := Nat.div_mul_cancel div
  have pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) div)
    (lt_of_lt_of_le (by decide) hx.large)
  simpa only [← weight_repeat hx,pn] using density_arithmetic pos hx.2.2.le cop

theorem density_prime (hx : PrimeWord n p x) :
    densityLabel n (traffic (Defect.register n x) 1) = p :=
  density_coprime hx.2.1 hx.2.2 (hx.1.coprime_iff_not_dvd.mpr
    (fun d => hx.2.2.2.2.not_ge (Nat.le_of_dvd hx.2.2.2.1 d)))

theorem traffic_one_prime (hx : PrimeWord n p x) (hy : PrimeWord n q y)
    (h : traffic (Defect.register n x) 1 = traffic (Defect.register n y) 1) : p = q := by
  rw [← density_prime hx,← density_prime hy,h]

assert_kernel_only count_pairs
assert_kernel_only upCount_register
assert_kernel_only weight_repeat
assert_kernel_only density_denominator
assert_kernel_only density_coprime
assert_kernel_only density_prime
assert_kernel_only traffic_one_prime
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
