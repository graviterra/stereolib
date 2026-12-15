import TetraStereo.Combinatorics.UniversalBinaryShapeFraction

/-!
# Bitwise selectors for loading interval endpoints

An independent selector at each bit uses one NOT, two ANDs and one OR.
The two words at a selector have the same public width. All padding
and sign reversal are fixed wiring.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Load
open HexagonCage.Runtime

def pick (s a b : Bool) : Bool := (s && a) || (!s && b)

theorem pick_spec (s a b : Bool) : pick s a b = if s then a else b := by
  cases s <;> simp [pick]

def word (s : Bool) (a b : Word) : Meter Word :=
  ⟨List.zipWith (pick s) a b, 4 * min a.length b.length⟩

theorem word_out (s : Bool) (a b : Word) (h : a.length = b.length) :
    (word s a b).out = if s then a else b := by
  change List.zipWith (pick s) a b = _
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      have e : as.length = bs.length := Nat.succ.inj h
      cases s <;> simp [pick_spec, ih bs e]

def mux (s : Bool) (a b : Fraction) : Meter Fraction :=
  Fraction.assemble (word s a.pos b.pos) (word s a.neg b.neg) (word s a.den b.den)

theorem mux_out (s : Bool) {a b : Fraction} (h : a.shape = b.shape) :
    (mux s a b).out = if s then a else b := by
  simp only [Fraction.shape, Prod.mk.injEq] at h
  simp only [mux, Fraction.assemble, word_out s _ _ h.1,
    word_out s _ _ h.2.1, word_out s _ _ h.2.2]
  cases s <;> rfl

def Wide (B : ℕ) (v : Fraction) := v.shape = (B,B,B)

theorem mux_steps {s : Bool} {a b : Fraction} {B : ℕ} (h : Wide B a) (k : Wide B b) :
    (mux s a b).steps = 12 * B := by
  simp only [Wide, Fraction.shape, Prod.mk.injEq] at h k
  simp only [mux, Fraction.assemble, word, h.1, h.2.1, h.2.2, k.1, k.2.1, k.2.2, min_self]
  omega

def literal (B : ℕ) (q : ℚ) : Fraction := (Fraction.encode q).pad B

theorem literal_wide {B : ℕ} {q : ℚ} (h : (Fraction.encode q).width ≤ B) :
    Wide B (literal B q) := Fraction.pad_shape h

theorem literal_valid (B : ℕ) (q : ℚ) : (literal B q).Valid :=
  (Fraction.pad_valid _ _).mpr (Fraction.encode_spec _).1

theorem literal_read (B : ℕ) (q : ℚ) : (literal B q).read = q :=
  (Fraction.pad_read _ _).trans (Fraction.encode_spec _).2

theorem literal_flip (B : ℕ) (q : ℚ) : (literal B q).flip = literal B (-q) := by
  simp only [literal, Fraction.flip, Fraction.pad, Fraction.encode, Rat.num_neg_eq_neg_num,
    Rat.den_neg_eq_den, neg_neg]

theorem Wide.flip {B : ℕ} {v : Fraction} (h : Wide B v) : Wide B v.flip := by
  simp only [Wide, Fraction.shape, Prod.mk.injEq] at h
  simp only [Wide, Fraction.shape, Fraction.flip, h.1, h.2.1, h.2.2]

assert_kernel_only pick_spec
assert_kernel_only word_out
assert_kernel_only mux_out
assert_kernel_only mux_steps
assert_kernel_only literal_flip
assert_kernel_only Wide.flip

end TetraStereo.Combinatorics.Universal.Binary.Load
