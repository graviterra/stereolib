import TetraStereo.Combinatorics.UniversalBinaryWordBase
import Mathlib.Data.Nat.Size

/-!
# Schoolbook multiplication as a Boolean circuit

At each row the multiplier bit gates a copy of the other operand.
A single ripple addition combines it with the shifted partial product.
The redundant high bit is discarded by wiring. Its removal preserves
the entire value for every input. The shorter width controls the number
of rows, which keeps the gate count bilinear even for unbalanced words.
-/

namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime

/-- Canonical input encoding, also used to state the minimum input width. -/
def bits (n : ℕ) : Word := n.bits

theorem bits_val (n : ℕ) : val (bits n) = n := by
  unfold bits
  induction n using Nat.binaryRec' with
  | zero => simp [val]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h,val,ih]
    cases b <;> simp [digit,Nat.bit]
    omega

theorem bits_length (n : ℕ) : (bits n).length = n.size := Nat.size_eq_bits_len n

private def maskBits (x : Bool) (b : Word) := b.map fun y => x && y

private theorem mask_val (x : Bool) (b : Word) :
    val (maskBits x b) = digit x * val b := by
  induction b with
  | nil => simp [maskBits,val]
  | cons y ys ih =>
    change digit (x && y) + 2 * val (maskBits x ys) = digit x * (digit y + 2 * val ys)
    rw [ih]
    cases x <;> simp [digit]

private theorem zero_val (n : ℕ) : val (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,val,digit,ih]

private def product : Word → Word → Meter Word
  | [], b => ⟨List.replicate b.length false,0⟩
  | x :: xs, b =>
    let r := product xs b
    let s := add (false :: r.out) (maskBits x b)
    ⟨s.out.take (xs.length + 1 + b.length), r.steps + b.length + s.steps⟩

private theorem product_val (a b : Word) : val (product a b).out = val a * val b := by
  induction a with
  | nil => simp [product,zero_val,val]
  | cons x xs ih =>
    have h : val (add (false :: (product xs b).out) (maskBits x b)).out =
        val (x::xs) * val b := by
      rw [add_val,mask_val,val,val,ih]
      change 0 + 2 * (val xs * val b) + digit x * val b = (digit x + 2 * val xs) * val b
      ring
    have bd := Nat.mul_lt_mul_of_lt_of_lt (val_lt (x::xs)) (val_lt b)
    rw [← pow_add,List.length_cons,← h] at bd
    simp only [product,val_take _ _ bd,h]

private theorem product_length (a b : Word) :
    (product a b).out.length = a.length + b.length := by
  induction a with
  | nil => simp [product]
  | cons x xs ih =>
    simp only [product,List.length_take,(add_size _ _).1,List.length_cons,ih,
      maskBits,List.length_map]
    omega

private theorem product_steps (a b : Word) (h : a.length ≤ b.length) :
    (product a b).steps ≤ 11 * a.length * b.length := by
  induction a with
  | nil => simp [product]
  | cons x xs ih =>
    rw [List.length_cons] at h
    have bound := ih (by omega)
    simp only [product,(add_size _ _).2,List.length_cons,product_length,maskBits,List.length_map]
    rw [show 11 * (xs.length + 1) * b.length =
      11 * xs.length * b.length + 11 * b.length by ring]
    omega

def mul (a b : Word) : Meter Word :=
  if a.length ≤ b.length then product a b else product b a

theorem mul_val (a b : Word) : val (mul a b).out = val a * val b := by
  unfold mul
  split <;> simp [product_val,mul_comm]

theorem mul_size (a b : Word) : (mul a b).out.length = a.length + b.length := by
  unfold mul
  split <;> simp [product_length,add_comm]

theorem mul_length (a b : Word) : (mul a b).out.length ≤ a.length + b.length :=
  (mul_size a b).le

theorem mul_cost (a b : Word) : (mul a b).steps ≤ 11 * a.length * b.length := by
  unfold mul
  split
  · exact product_steps _ _ (by assumption)
  · rw [mul_right_comm]
    exact product_steps _ _ (by omega)

theorem mul_steps (a b : Word) : (mul a b).steps ≤ 40*(a.length+1)*(b.length+1) := by
  apply (mul_cost a b).trans
  gcongr <;> omega

private theorem product_same {a b c d : Word} (h : a.length = c.length)
    (k : b.length = d.length) : (product a b).steps = (product c d).steps := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => rfl
    | cons => simp at h
  | cons x xs ih =>
    cases c with
    | nil => simp at h
    | cons y ys =>
      have e : xs.length = ys.length := Nat.succ.inj h
      simp only [product,(add_size _ _).2,List.length_cons,product_length,maskBits,
        List.length_map,ih e,e,k]

theorem mul_same {a b c d : Word} (h : a.length = c.length) (k : b.length = d.length) :
    (mul a b).steps = (mul c d).steps := by
  simp only [mul,h,k]
  split
  · exact product_same h k
  · exact product_same k h

assert_kernel_only mul_same
assert_kernel_only bits_val
assert_kernel_only bits_length
assert_kernel_only val_take
assert_kernel_only mul_val
assert_kernel_only mul_size
assert_kernel_only mul_length
assert_kernel_only mul_cost
assert_kernel_only mul_steps

end TetraStereo.Combinatorics.Universal.Binary
