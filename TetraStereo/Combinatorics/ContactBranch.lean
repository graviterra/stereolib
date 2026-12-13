import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import TetraStereo.KernelOnly

/-! # Selecting a row and switching a pair of readings

After anchoring one sign, the header bit chooses between two weights
in a single subset-sum equation. The supports store the positions of
the remaining one bits. Separately, a common offset of nine switches
two XOR readings in five digits, with a unique digit string in each mode.
The seven-digit transition uses a cyclic offset of 43 modulo 133.
-/

namespace TetraStereo.Combinatorics.ContactBranch

open Finset
open scoped Classical

section Rows

variable {A B : Type*}

/-- The first block has one row per light position. The second has
one distinguished row and one row per heavy position. -/
abbrev Row (A B : Type*) := A ⊕ Option B

structure Bits (A B : Type*) where
  header : Bool
  light : Finset A
  heavy : Finset B

/-- The distinguished row's indicator is header minus the sum of
the heavy bits. It is subtracted from each light bit. -/
def base (x : Bits A B) : ℤ := (if x.header then 1 else 0) - x.heavy.card

noncomputable def selector (x : Bits A B) : Row A B → ℤ
  | .inl i => (if i ∈ x.light then 1 else 0) - base x
  | .inr none => base x
  | .inr (some j) => if j ∈ x.heavy then 1 else 0

variable [Fintype A]

def Valid (x : Bits A B) : Prop :=
  x.light.card + Fintype.card A * x.heavy.card =
    if x.header then Fintype.card A else 1

def encode : Row A B → Bits A B
  | .inl i => ⟨false,{i},∅⟩
  | .inr none => ⟨true,univ,∅⟩
  | .inr (some j) => ⟨true,∅,{j}⟩

theorem valid_encode (r : Row A B) : Valid (encode r) := by
  rcases r with i | (_ | j) <;> simp [Valid,encode]

theorem selector_encode (r s : Row A B) :
    selector (encode r) s = if s = r then 1 else 0 := by
  rcases r with i | (_ | j) <;> rcases s with k | (_ | l) <;> simp [selector,encode,base]

theorem injective : Function.Injective (encode (A := A) (B := B)) := by
  intro r s eq
  have e := congrArg (fun x => selector x r) eq
  simp only [selector_encode,if_true] at e
  by_contra ne
  simp [ne] at e

/-- Weight one forces a singleton in the light block. Weight equal
to its size forces either the full light block or one heavy position. -/
theorem valid_iff (size : 2 ≤ Fintype.card A) (x : Bits A B) :
    Valid x ↔ ∃! r : Row A B, encode r = x := by
  constructor
  · intro ok
    suffices ∃ r : Row A B, encode r = x by
      obtain ⟨r,rfl⟩ := this
      exact ⟨r,rfl,fun s eq => injective eq⟩
    obtain ⟨h,X,Y⟩ := x
    change X.card + Fintype.card A * Y.card = (if h then Fintype.card A else 1) at ok
    have small : Y.card ≤ 1 := by
      by_contra! large
      have := Nat.mul_le_mul_left (Fintype.card A) large
      split at ok <;> omega
    rcases (show Y.card = 0 ∨ Y.card = 1 by omega) with zero | one
    · obtain rfl := card_eq_zero.mp zero
      cases h <;> simp at ok
      · obtain ⟨i,rfl⟩ := card_eq_one.mp ok
        exact ⟨.inl i,rfl⟩
      · obtain rfl := X.card_eq_iff_eq_univ.mp ok
        exact ⟨.inr none,rfl⟩
    · obtain ⟨j,rfl⟩ := card_eq_one.mp one
      cases h <;> simp at ok
      · omega
      · obtain rfl := ok
        exact ⟨.inr (some j),rfl⟩
  · rintro ⟨r,rfl,_⟩
    exact valid_encode r

/-- The same normalized lift can retrieve any integer column of a table. -/
theorem lookup [Fintype B] (r : Row A B) (f : Row A B → ℤ) :
    ∑ s, selector (encode r) s * f s = f r := by
  simp [selector_encode,ite_mul]

end Rows

section Digits

abbrev Five := Fin 5 → Fin 2
abbrev Three := Fin 3 → Fin 2

def digits (n x : ℕ) (i : Fin n) : Fin 2 := ⟨x / 2^i.val % 2, by omega⟩

def pack5 (d : Five) :=
  (d 0).val + 2 * (d 1).val + 4 * (d 2).val + 8 * (d 3).val + 16 * (d 4).val

def pack3 (d : Three) := (d 0).val + 2 * (d 1).val + 4 * (d 2).val

/-- Addition in Fin 2 is XOR. The extra bit at position three is
unread, as is position two for the leftover site. -/
def read5 (d : Five) := (d 0 + d 1).val + 2 * (d 2 + d 4).val

def read3 (d : Three) := d 0 + d 1

def matrix : Fin 4 → Fin 4 → ℕ :=
  ![![11,0,3,8], ![2,1,10,9], ![19,12,7,4], ![14,13,6,5]]

def leftover : Fin 2 → Fin 2 → ℕ := ![![3,0], ![2,1]]

theorem five_table : ∀ u v : Fin 4,
    matrix u v + 9 < 32 ∧ read5 (digits 5 (matrix u v)) = u.val ∧
    read5 (digits 5 (matrix u v + 9)) = v.val := by decide +kernel

theorem three_table : ∀ u v : Fin 2,
    leftover u v + 1 < 8 ∧ read3 (digits 3 (leftover u v)) = u ∧
    read3 (digits 3 (leftover u v + 1)) = v := by decide +kernel

theorem unique5 : Function.Injective pack5 := by
  intro d e h
  unfold pack5 at h
  funext i
  fin_cases i
  · change d 0 = e 0; omega
  · change d 1 = e 1; omega
  · change d 2 = e 2; omega
  · change d 3 = e 3; omega
  · change d 4 = e 4; omega

theorem unique3 : Function.Injective pack3 := by
  intro d e h
  unfold pack3 at h
  funext i
  fin_cases i
  · change d 0 = e 0; omega
  · change d 1 = e 1; omega
  · change d 2 = e 2; omega

theorem switch5 (u v : Fin 4) (offset : Bool) :
    ∃ d : Five, (∀ e, pack5 e = matrix u v + (if offset then 9 else 0) ↔ e = d) ∧
      read5 d = (if offset then v.val else u.val) := by
  obtain ⟨bound,first,second⟩ := five_table u v
  let x := matrix u v + (if offset then 9 else 0)
  have lt : x < 32 := by unfold x; split <;> omega
  have pack := (show ∀ m : Fin 32, pack5 (digits 5 m.val) = m.val by decide +kernel) ⟨x,lt⟩
  refine ⟨digits 5 x,fun e => ⟨fun h => unique5 (h.trans pack.symm),fun h => h.symm ▸ pack⟩,?_⟩
  cases offset <;> simp [x,first,second]

theorem switch3 (u v : Fin 2) (offset : Bool) :
    ∃ d : Three, (∀ e, pack3 e = leftover u v + (if offset then 1 else 0) ↔ e = d) ∧
      read3 d = (if offset then v else u) := by
  obtain ⟨bound,first,second⟩ := three_table u v
  let x := leftover u v + (if offset then 1 else 0)
  have lt : x < 8 := by unfold x; split <;> omega
  have pack := (show ∀ m : Fin 8, pack3 (digits 3 m.val) = m.val by decide +kernel) ⟨x,lt⟩
  refine ⟨digits 3 x,fun e => ⟨fun h => unique3 (h.trans pack.symm),fun h => h.symm ▸ pack⟩,?_⟩
  cases offset <;> simp [x,first,second]

/-- The low three output bits use digit pairs (0,5), (1,3), (2,4).
Digit six is free. -/
def read7 (d : Fin 7 → Fin 2) :=
  (d 0 + d 5).val + 2 * (d 1 + d 3).val + 4 * (d 2 + d 4).val

def triple : Fin 8 → Fin 8 → ℕ :=
  ![![84,63,43,30,127,117,33,97],
    ![31,52,62,75,116,126,96,65],
    ![41,22,125,119,35,105,72,28],
    ![54,73,118,124,104,67,60,40],
    ![123,111,49,113,80,26,78,59],
    ![110,122,112,81,58,79,27,46],
    ![51,121,82,24,70,57,45,115],
    ![120,83,56,50,25,38,114,77]]

set_option maxRecDepth 4096 in
theorem seven_table : ∀ u v : Fin 8,
    let x := triple u v
    let y := (x + 43) % 133
    x < 128 ∧ y < 128 ∧ read7 (digits 7 x) = u.val ∧
      read7 (digits 7 y) = v.val ∧ (y + 90) % 133 = x := by decide +kernel

end Digits

assert_kernel_only TetraStereo.Combinatorics.ContactBranch.valid_encode
assert_kernel_only TetraStereo.Combinatorics.ContactBranch.selector_encode
assert_kernel_only TetraStereo.Combinatorics.ContactBranch.injective
assert_kernel_only TetraStereo.Combinatorics.ContactBranch.valid_iff
assert_kernel_only TetraStereo.Combinatorics.ContactBranch.lookup
assert_kernel_only TetraStereo.Combinatorics.ContactBranch.five_table
assert_kernel_only TetraStereo.Combinatorics.ContactBranch.three_table
assert_kernel_only TetraStereo.Combinatorics.ContactBranch.unique5
assert_kernel_only TetraStereo.Combinatorics.ContactBranch.unique3
assert_kernel_only TetraStereo.Combinatorics.ContactBranch.switch5
assert_kernel_only TetraStereo.Combinatorics.ContactBranch.switch3
assert_kernel_only TetraStereo.Combinatorics.ContactBranch.seven_table

end TetraStereo.Combinatorics.ContactBranch
