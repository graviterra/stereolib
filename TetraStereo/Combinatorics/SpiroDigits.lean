import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Basic
import TetraStereo.KernelOnly

/-! # Dyadic positions from ordered reflections

A true bit reflects about the current centre. The first bit is the outermost
operation in the composition. In units of the smallest gap, the successive
gaps are powers of two in decreasing order, ending with the unit displacement
to the initial point. The sign of each gap is the parity of the prefix ending
there. All statements include the empty word.
-/

namespace TetraStereo.Combinatorics.SpiroDigits

/-- Running XOR starting with a given parity. -/
def cumulativeFrom (p : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (p ^^ b) :: cumulativeFrom (p ^^ b) bs

/-- Recover the toggles by comparing consecutive parities. -/
def recoverFrom (p : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (p ^^ b) :: recoverFrom b bs

theorem recover_cumulative (p : Bool) (w : List Bool) :
    recoverFrom p (cumulativeFrom p w) = w := by
  induction w generalizing p with
  | nil => rfl
  | cons b bs ih => cases p <;> cases b <;> simp [cumulativeFrom, recoverFrom, ih]

theorem cumulative_recover (p : Bool) (w : List Bool) :
    cumulativeFrom p (recoverFrom p w) = w := by
  induction w generalizing p with
  | nil => rfl
  | cons b bs ih => cases p <;> cases b <;> simp [cumulativeFrom, recoverFrom, ih]

theorem cumulative_length (p : Bool) (w : List Bool) :
    (cumulativeFrom p w).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons b bs ih => simp [cumulativeFrom, ih]

theorem cumulative_bijective (p : Bool) : Function.Bijective (cumulativeFrom p) := by
  constructor
  · intro a b h
    simpa only [recover_cumulative] using congrArg (recoverFrom p) h
  · exact fun w => ⟨recoverFrom p w, cumulative_recover p w⟩

/-- True parity contributes a negative gap. Divide by 2^length for unit scale. -/
def numerator : List Bool → ℤ
  | [] => 0
  | b :: bs =>
    (if b then -(↑(2 ^ bs.length : ℕ) : ℤ) else ↑(2 ^ bs.length : ℕ)) + numerator bs

/-- Binary index read most significant digit first, with true denoting 0. -/
def index : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 ^ bs.length + index bs
  | true :: bs => index bs

def gridValue (r k : ℕ) : ℤ := 2 * (k : ℤ) + 1 - ↑(2 ^ r : ℕ)

theorem numerator_eq (w : List Bool) : numerator w = gridValue w.length (index w) := by
  unfold gridValue
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [numerator, index, List.length_cons,
      Bool.false_eq_true, if_false, if_true] <;> omega

theorem index_lt (w : List Bool) : index w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b bs ih => cases b <;> simp only [index, List.length_cons] <;> omega

theorem index_inj {a b : List Bool} (len : a.length = b.length) (h : index a = index b) :
    a = b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have hl : xs.length = ys.length := by simpa using len
      have hx := index_lt xs
      have hy := index_lt ys
      rw [← hl] at hy
      cases x <;> cases y <;> simp only [index, ← hl] at h
      · exact congrArg (List.cons false) (ih hl (by omega))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih hl h)

theorem index_onto (r k : ℕ) (h : k < 2 ^ r) :
    ∃ w : List Bool, w.length = r ∧ index w = k := by
  induction r generalizing k with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simp only [index] at *
    omega
  | succ r ih =>
    rw [Nat.pow_succ] at h
    by_cases low : k < 2 ^ r
    · obtain ⟨w, hl, hw⟩ := ih k low
      exact ⟨true :: w, congrArg Nat.succ hl, hw⟩
    · obtain ⟨w, hl, hw⟩ := ih (k - 2 ^ r) (by omega)
      refine ⟨false :: w, congrArg Nat.succ hl, ?_⟩
      rw [index, hl, hw]
      omega

abbrev Words (r : ℕ) := {w : List Bool // w.length = r}

abbrev Grid (r : ℕ) := {z : ℤ // ∃ k : ℕ, k < 2 ^ r ∧ z = gridValue r k}

def signedGrid (r : ℕ) (w : Words r) : Grid r :=
  ⟨numerator w.val, index w.val, by simpa only [w.property] using index_lt w.val,
    by rw [numerator_eq, w.property]⟩

theorem signedGrid_bijective (r : ℕ) : Function.Bijective (signedGrid r) := by
  constructor
  · intro a b h
    have he : numerator a.val = numerator b.val := congrArg Subtype.val h
    rw [numerator_eq, numerator_eq, a.property, b.property] at he
    unfold gridValue at he
    exact Subtype.ext (index_inj (a.property.trans b.property.symm) (by omega))
  · intro z
    obtain ⟨k, hk, hz⟩ := z.property
    obtain ⟨w, hl, hw⟩ := index_onto r k hk
    refine ⟨⟨w, hl⟩, Subtype.ext ?_⟩
    change numerator w = z.val
    rw [numerator_eq, hl, hw, hz]

/-- Start from even parity so that a first toggle gives the negative sign. -/
def prefixWord (r : ℕ) (w : Words r) : Words r :=
  ⟨cumulativeFrom false w.val, (cumulative_length false w.val).trans w.property⟩

theorem prefixWord_bijective (r : ℕ) : Function.Bijective (prefixWord r) := by
  constructor
  · intro a b h
    exact Subtype.ext ((cumulative_bijective false).1 (congrArg Subtype.val h))
  · intro w
    obtain ⟨v, hv⟩ := (cumulative_bijective false).2 w.val
    have hl := cumulative_length false v
    rw [hv, w.property] at hl
    exact ⟨⟨v, hl.symm⟩, Subtype.ext hv⟩

/-- Compose optional reflections centred at t, then t + the largest gap, and so on.
The rightmost operation acts first on the initial point. -/
def meridian (t : ℤ) : List Bool → ℤ
  | [] => t
  | b :: bs =>
    let x := meridian (t + ↑(2 ^ bs.length : ℕ)) bs
    if b then 2 * t - x else x

private theorem negate_parity (w : List Bool) :
    numerator (cumulativeFrom true w) = -numerator (cumulativeFrom false w) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [cumulativeFrom, numerator, cumulative_length] <;> omega

theorem meridian_eq (t : ℤ) (w : List Bool) :
    meridian t w = t + numerator (cumulativeFrom false w) := by
  induction w generalizing t with
  | nil => simp [meridian, cumulativeFrom, numerator]
  | cons b bs ih =>
    cases b <;> simp [meridian, cumulativeFrom, numerator, cumulative_length, ih, negate_parity] <;>
      omega

/-- Displacement from the first centre, measured in smallest-gap units. -/
def position (r : ℕ) (w : Words r) : Grid r := signedGrid r (prefixWord r w)

theorem position_bijective (r : ℕ) : Function.Bijective (position r) :=
  (signedGrid_bijective r).comp (prefixWord_bijective r)

theorem meridian_position (t : ℤ) (r : ℕ) (w : Words r) :
    meridian t w.val = t + (position r w).val := meridian_eq t w.val

theorem words_separate (t : ℤ) {a b : List Bool} (len : a.length = b.length)
    (h : meridian t a = meridian t b) : a = b := by
  rw [meridian_eq, meridian_eq] at h
  have he : position a.length ⟨a, rfl⟩ = position a.length ⟨b, len.symm⟩ :=
    Subtype.ext (add_left_cancel h)
  exact congrArg Subtype.val ((position_bijective a.length).1 he)

assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.recover_cumulative
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.cumulative_recover
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.cumulative_length
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.cumulative_bijective
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.numerator_eq
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.index_lt
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.index_inj
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.index_onto
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.signedGrid_bijective
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.prefixWord_bijective
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.meridian_eq
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.position_bijective
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.meridian_position
assert_kernel_only TetraStereo.Combinatorics.SpiroDigits.words_separate

end TetraStereo.Combinatorics.SpiroDigits
