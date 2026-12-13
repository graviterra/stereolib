import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.Tuple.Basic
import TetraStereo.KernelOnly

/-! # A binary check with independent sign choices

The extra signs have weights 1, then the powers of two starting
at 1, then one final 1. For every choice of these signs the check
has a unique signed completion when the input parity is correct.
Over the integers only evenness of the original arm sum remains.
-/

namespace TetraStereo.Combinatorics.ContactNormal

def Sign (s : ℤ) : Prop := s = -1 ∨ s = 1

variable {d : ℕ}

def Signs (q : Fin d → ℤ) : Prop := ∀ i, Sign (q i)

def value (q : Fin d → ℤ) : ℤ := ∑ i, 2^i.val * q i

/-- Include length zero as the singleton interval containing zero. -/
def Band (d : ℕ) (y : ℤ) : Prop :=
  1 - 2^d ≤ y ∧ y ≤ 2^d - 1 ∧ (y + 2^d - 1) % 2 = 0

theorem value_step (q : Fin (d+1) → ℤ) :
    value q = value (q ∘ Fin.castSucc) + 2^d * q (Fin.last d) := by
  unfold value
  rw [Fin.sum_univ_castSucc]
  rfl

theorem band_of_signs {q : Fin d → ℤ} (hq : Signs q) : Band d (value q) := by
  induction d with
  | zero => simp [Band,value]
  | succ d ih =>
    have hi := ih (q := q ∘ Fin.castSucc) (fun i => hq i.castSucc)
    unfold Band at hi ⊢
    rw [value_step,pow_succ]
    rcases hq (Fin.last d) with h | h <;> rw [h] <;> simp only [mul_neg,mul_one] <;> omega

private theorem last_sign {q : Fin (d+1) → ℤ} (hq : Signs q) :
    q (Fin.last d) = if value q < 0 then -1 else 1 := by
  have hi := band_of_signs (q := q ∘ Fin.castSucc) (fun i => hq i.castSucc)
  unfold Band at hi
  rw [value_step]
  rcases hq (Fin.last d) with h | h <;> rw [h] <;> simp only [mul_neg,mul_one] <;>
    split <;> omega

theorem signed_injective {q r : Fin d → ℤ} (hq : Signs q) (hr : Signs r)
    (eq : value q = value r) : q = r := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    have last : q (Fin.last d) = r (Fin.last d) := by rw [last_sign hq,eq,← last_sign hr]
    rw [value_step,value_step r,last] at eq
    have tail := ih (q := q ∘ Fin.castSucc) (r := r ∘ Fin.castSucc)
      (fun i => hq i.castSucc) (fun i => hr i.castSucc) (add_right_cancel eq)
    funext i
    exact Fin.lastCases last (fun j => congrFun tail j) i

theorem signed_exists {y : ℤ} (hy : Band d y) : ∃ q : Fin d → ℤ, Signs q ∧ value q = y := by
  induction d generalizing y with
  | zero =>
    simp [Band] at hy
    exact ⟨fun _ => 1, fun i => i.elim0, by simp [value]; omega⟩
  | succ d ih =>
    let s : ℤ := if y < 0 then -1 else 1
    have hs : Sign s := by unfold s Sign; split <;> simp
    have rem : Band d (y - 2^d * s) := by
      unfold Band at hy ⊢
      rw [pow_succ] at hy
      unfold s
      split <;> simp only [mul_neg,mul_one] <;> omega
    obtain ⟨q,hq,eq⟩ := ih rem
    refine ⟨Fin.snoc q s,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hs
      · simpa only [Fin.snoc_castSucc] using hq j
    · have tail : (Fin.snoc q s : Fin (d+1) → ℤ) ∘ Fin.castSucc = q := by
        funext i
        simp only [Function.comp_apply,Fin.snoc_castSucc]
      rw [value_step,tail,eq,Fin.snoc_last,sub_add_cancel]

/-- Every odd integer strictly between the two powers has exactly
one representation, and no other integer has a representation. -/
theorem signed_binary (y : ℤ) :
    (∃! q : Fin (d+1) → ℤ, Signs q ∧ value q = y) ↔
      1 - 2^(d+1) ≤ y ∧ y ≤ 2^(d+1) - 1 ∧ y % 2 = 1 := by
  constructor
  · rintro ⟨q,⟨hq,rfl⟩,_⟩
    have h := band_of_signs hq
    unfold Band at h
    rw [pow_succ] at h ⊢
    omega
  · intro h
    have inside : Band (d+1) y := by
      unfold Band
      rw [pow_succ] at h ⊢
      omega
    obtain ⟨q,hq,eq⟩ := signed_exists inside
    exact ⟨q,⟨hq,eq⟩,fun r hr => signed_injective hr.1 hq (hr.2.trans eq.symm)⟩

def Equation (A b z X : ℤ) (q : Fin d → ℤ) : Prop :=
  A - 2 * b * z + 2 * X = 2 * value q

/-- The coefficient of the lowest digit is one after division by two.
The original arms, anchor and extra arms are held fixed. -/
theorem integer_iff (d : ℕ) (A b z X : ℤ) :
    (∃ q : Fin (d+1) → ℤ, Equation A b z X q) ↔ A % 2 = 0 := by
  constructor
  · rintro ⟨q,h⟩
    unfold Equation at h
    rw [mul_assoc] at h
    omega
  · intro h
    let y := A / 2 - b * z + X
    let q : Fin (d+1) → ℤ := fun i => if i = 0 then y else 0
    have eq : value q = y := by simp [value,q]
    refine ⟨q,?_⟩
    unfold Equation
    rw [eq,mul_assoc]
    unfold y
    omega

/-- The two outer weights are both one. -/
def extra (l : ℤ) (x : Fin d → ℤ) (r : ℤ) := l + value x + r

theorem extra_range {l r : ℤ} {x : Fin (d+1) → ℤ}
    (hl : Sign l) (hx : Signs x) (hr : Sign r) :
    -(2^(d+1) + 1) ≤ extra l x r ∧ extra l x r ≤ 2^(d+1) + 1 ∧ extra l x r % 2 = 1 := by
  have h := band_of_signs hx
  unfold Band at h
  unfold Sign at hl hr
  unfold extra
  rw [pow_succ] at h ⊢
  omega

/-- The only signed obstruction is parity of the shifted half-sum.
The extra signs can be prescribed independently. -/
theorem completion {A b z l r : ℤ} {x : Fin (d+1) → ℤ}
    (even : A % 2 = 0) (hl : Sign l) (hx : Signs x) (hr : Sign r)
    (low : 2 - 2^(d+1) ≤ A / 2 - b*z) (high : A / 2 - b*z ≤ 2^(d+1) - 2) :
    (∃! q : Fin (d+2) → ℤ, Signs q ∧ Equation A b z (extra l x r) q) ↔
      (A / 2 - b*z) % 2 = 0 := by
  have h := extra_range hl hx hr
  let y := A / 2 - b*z + extra l x r
  have eq (q : Fin (d+2) → ℤ) : Equation A b z (extra l x r) q ↔ value q = y := by
    unfold Equation y
    rw [mul_assoc]
    omega
  simp only [eq]
  rw [signed_binary, pow_succ (2 : ℤ) (d+1)]
  unfold y
  omega

section Support

open Finset

variable {I : Type*}

def total (S : Finset I) (s t : I → ℤ) := ∑ i ∈ S, (s i - t i)

theorem total_bound (S : Finset I) {s t : I → ℤ} (hs : ∀ i, Sign (s i)) (ht : ∀ i, Sign (t i)) :
    total S s t % 2 = 0 ∧ -(S.card : ℤ) ≤ total S s t / 2 ∧ total S s t / 2 ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [total]
  | @insert i S hi ih =>
    have a := hs i
    have b := ht i
    unfold Sign at a b
    unfold total at ih ⊢
    rw [sum_insert hi,card_insert_of_notMem hi, Nat.cast_add,Nat.cast_one]
    omega

theorem check_iff (S : Finset I) {s t : I → ℤ} (hs : ∀ i, Sign (s i)) (ht : ∀ i, Sign (t i))
    {b z l r : ℤ} {x : Fin (d+1) → ℤ} (hb : b = 0 ∨ b = 1) (hz : Sign z)
    (hl : Sign l) (hx : Signs x) (hr : Sign r) (size : (S.card : ℤ) + 3 ≤ 2^(d+1)) :
    (∃! q : Fin (d+2) → ℤ, Signs q ∧ Equation (total S s t) b z (extra l x r) q) ↔
      total S s t / 2 % 2 = b := by
  obtain ⟨even,low,high⟩ := total_bound S hs ht
  have shift : b*z = 0 ∧ b = 0 ∨ (b*z = 1 ∨ b*z = -1) ∧ b = 1 := by
    rcases hb with rfl | rfl <;> rcases hz with rfl | rfl <;> decide
  rw [completion (b := b) (z := z) even hl hx hr (by omega) (by omega)]
  omega

/-- In the integer shadow this is exactly the single linear check
on the sums of the paired coordinates modulo two. -/
theorem integer_support_iff (S : Finset I) (s t : I → ℤ) (d : ℕ) (b z X : ℤ) :
    (∃ q : Fin (d+1) → ℤ, Equation (total S s t) b z X q) ↔
      (∑ i ∈ S, (s i + t i)) % 2 = 0 := by
  rw [integer_iff,total,sum_sub_distrib,sum_add_distrib]
  omega

def weight (S : Finset I) (s t : I → ℤ) : ℤ := ∑ i ∈ S, if s i = t i then 0 else 1

theorem reading_parity (S : Finset I) {s t : I → ℤ}
    (hs : ∀ i, Sign (s i)) (ht : ∀ i, Sign (t i)) :
    total S s t / 2 % 2 = weight S s t % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [total,weight]
  | @insert i S hi ih =>
    have a := hs i
    have b := ht i
    unfold Sign at a b
    unfold total weight at ih ⊢
    rw [sum_insert hi,sum_insert hi]
    split <;> omega

/-- A failure of the parity check excludes every signed completion. -/
theorem possible_iff (S : Finset I) {s t : I → ℤ} (hs : ∀ i, Sign (s i)) (ht : ∀ i, Sign (t i))
    {b z l r : ℤ} {x : Fin (d+1) → ℤ} (hb : b = 0 ∨ b = 1) (hz : Sign z)
    (hl : Sign l) (hx : Signs x) (hr : Sign r) (size : (S.card : ℤ) + 3 ≤ 2^(d+1)) :
    (∃ q : Fin (d+2) → ℤ, Signs q ∧ Equation (total S s t) b z (extra l x r) q) ↔
      weight S s t % 2 = b := by
  rw [← reading_parity S hs ht,← check_iff S hs ht hb hz hl hx hr size]
  constructor
  · rintro ⟨q,hq,eq⟩
    refine ⟨q,⟨hq,eq⟩,?_⟩
    rintro p ⟨hp,h⟩
    unfold Equation at eq h
    exact signed_injective hp hq (by omega)
  · exact ExistsUnique.exists

end Support

assert_kernel_only TetraStereo.Combinatorics.ContactNormal.value_step
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.band_of_signs
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.signed_injective
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.signed_exists
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.signed_binary
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.integer_iff
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.extra_range
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.completion
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.total_bound
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.check_iff
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.integer_support_iff
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.reading_parity
assert_kernel_only TetraStereo.Combinatorics.ContactNormal.possible_iff

end TetraStereo.Combinatorics.ContactNormal
