import TetraStereo.Combinatorics.UniversalMolClarPhysicalDirections50

/-! # Exact bit masks for 25 by 25 support tests

Rows are indexed by right slots and columns by left slots. A
binary matrix is stored in a natural number, least significant
row first. All bits, including unused high bits, are checked.
-/
namespace TetraStereo.Clar.Physical.Tile
open Finset Quantum Patch50 Packed
open scoped Classical

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => (f 0 % 2^25) ||| ((pack n fun k => f (k+1)) <<< 25)

theorem at_bit (n : ℕ) (f : ℕ → ℕ) (k l : ℕ) (h : l < 25) :
    (pack n f).testBit (25*k+l) = (decide (k < n) && (f k).testBit l) := by
  induction n generalizing k f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
    cases k with
    | zero => simp [h,h.not_ge]
    | succ k =>
      have q : 25 * (k+1)+l ≥ 25 := by omega
      rw [decide_eq_false q.not_gt,decide_eq_true q,
        show 25*(k+1)+l-25 = 25*k+l by omega,ih]
      simp

def block (f : ℕ → ℕ) := pack 25 f

theorem empty (f g : ℕ → ℕ) : block f &&& block g = 0 ↔
    ∀ k l : Idx, ((f k.val).testBit l.val && (g k.val).testBit l.val) = false := by
  constructor
  · intro e k l
    have t := congrArg (fun x : ℕ => x.testBit (25*k.val+l.val)) e
    simpa only [block,Nat.testBit_and,at_bit _ _ _ _ l.isLt,decide_eq_true k.isLt,
      Bool.true_and,Nat.zero_testBit] using t
  intro e
  apply Nat.eq_of_testBit_eq
  intro i
  let k := i / 25
  let l := i % 25
  have a : l < 25 := Nat.mod_lt _ (by decide)
  have b : i = 25*k+l := (Nat.div_add_mod _ _).symm
  rw [b,Nat.testBit_and,block,block,at_bit _ _ _ _ a,at_bit _ _ _ _ a]
  by_cases h : k < 25
  · simpa only [decide_eq_true h,Bool.true_and,Nat.zero_testBit] using e ⟨k,h⟩ ⟨l,a⟩
  simp [h]

def neighbors (d : Record) (k : ℕ) := 2^(row 24 5 d ⟨k%25,Nat.mod_lt _ (by decide)⟩).val

theorem neighbor_bit (d : Record) (k l : Idx) :
    (neighbors d k.val).testBit l.val = decide (row 24 5 d k = l) := by
  rw [neighbors,Nat.testBit_two_pow]
  simp only [Nat.mod_eq_of_lt k.isLt,Fin.eta,Fin.val_inj]

def accept (d : Record) (b : ℕ) := (block (neighbors d) &&& b) == 0

theorem accept_iff (d : Record) (f : ℕ → ℕ) :
    accept d (block f) = true ↔ ∀ k : Idx, (f k.val).testBit (row 24 5 d k).val = false := by
  simp only [accept,beq_iff_eq,empty,neighbor_bit]
  constructor
  · intro h k
    simpa using h k (row 24 5 d k)
  intro h k l
  by_cases p : row 24 5 d k = l
  · subst l
    simp [h]
  simp [p]

assert_kernel_only at_bit
assert_kernel_only empty
assert_kernel_only accept_iff
end TetraStereo.Clar.Physical.Tile
