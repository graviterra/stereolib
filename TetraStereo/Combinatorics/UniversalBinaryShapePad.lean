import TetraStereo.Combinatorics.UniversalBinaryRationalChannel

/-!
# Public input widths and zero extension

High zero bits are free constants in the Boolean gate model. Padding
preserves the rational interpretation, including redundant channels.
Extending a short word needs no inspection of its contents.
-/
namespace TetraStereo.Combinatorics.Universal.Binary

def padWord (a : Word) (B : ℕ) := a ++ List.replicate (B - a.length) false

theorem padWord_length {a : Word} {B : ℕ} (h : a.length ≤ B) :
    (padWord a B).length = B := by
  rw [padWord, List.length_append, List.length_replicate, Nat.add_sub_of_le h]

private theorem zero_extend (a : Word) (n : ℕ) :
    val (a ++ List.replicate n false) = val a := by
  induction a with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.nil_append] at ih
      simp only [List.nil_append, List.replicate_succ, val, digit, ih]
      rfl
  | cons a as ih => simp only [List.cons_append, val, ih]

theorem padWord_val (a : Word) (B : ℕ) : val (padWord a B) = val a :=
  zero_extend a _

namespace Fraction

def shape (x : Fraction) := (x.pos.length, x.neg.length, x.den.length)

def pad (x : Fraction) (B : ℕ) : Fraction :=
  ⟨padWord x.pos B, padWord x.neg B, padWord x.den B⟩

theorem pad_read (x : Fraction) (B : ℕ) : (x.pad B).read = x.read := by
  simp only [read, pad, padWord_val]

theorem pad_valid (x : Fraction) (B : ℕ) : (x.pad B).Valid ↔ x.Valid := by
  simp only [Valid, pad, padWord_val]

theorem pad_shape {x : Fraction} {B : ℕ} (h : x.width ≤ B) :
    (x.pad B).shape = (B,B,B) := by
  simp only [shape, pad, padWord_length (x.pos_le.trans h),
    padWord_length (x.neg_le.trans h), padWord_length (x.den_le.trans h)]

theorem pad_width {x : Fraction} {B : ℕ} (h : x.width ≤ B) :
    (x.pad B).width = B := by
  simp only [width, pad, padWord_length (x.pos_le.trans h),
    padWord_length (x.neg_le.trans h), padWord_length (x.den_le.trans h), max_self]

assert_kernel_only padWord_val
assert_kernel_only padWord_length
assert_kernel_only pad_read
assert_kernel_only pad_valid
assert_kernel_only pad_shape
assert_kernel_only pad_width
end Fraction
end TetraStereo.Combinatorics.Universal.Binary
