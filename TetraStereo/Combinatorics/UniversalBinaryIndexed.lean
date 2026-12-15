import TetraStereo.Combinatorics.UniversalBinaryBank

/-!
# Binary addresses for a bank of interval loaders

The raw row carries one binary address and the two endpoint slots.
Static addresses are the first zero-based positions of the corresponding
keys. The length of the table is a reserved off-table address. This
convention includes an empty table and allows repeated static keys.

The external encoding fixes the address on each input row. Each loader
compares it against a constant word using the Boolean equality circuit.
All switches, disabled as well as enabled, are included in the count.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime UniversalStereo UniversalCarbon

namespace Load

structure Indexed where
  address : Word
  lower : Slot
  upper : Slot

def decodeRows (target : Word) : List Indexed → Meter (List Row)
  | [] => ⟨[], 0⟩
  | r :: rs =>
    let hit := equal target r.address
    let tail := decodeRows target rs
    ⟨⟨hit.out, r.lower, r.upper⟩ :: tail.out, hit.steps + tail.steps⟩

variable {I : Type} [DecidableEq I]

def address (ks : List (Constraint I)) (k : Constraint I) : Word :=
  padWord (bits (ks.idxOf k)) ks.length.size

theorem address_val (ks : List (Constraint I)) (k : Constraint I) :
    val (address ks k) = ks.idxOf k := by
  rw [address, padWord_val, bits_val]

theorem address_width (ks : List (Constraint I)) (k : Constraint I) :
    (address ks k).length = ks.length.size := by
  apply padWord_length
  rw [bits_length]
  exact Nat.size_le_size List.idxOf_le_length

theorem match_out (ks : List (Constraint I)) (k c : Constraint I) (hk : k ∈ ks) :
    (equal (address ks k) (address ks (key c))).out = decide (key c = k) := by
  apply Bool.eq_iff_iff.mpr
  rw [equal_iff, address_val, address_val, List.idxOf_inj hk, decide_eq_true_eq, eq_comm]

theorem match_steps (ks : List (Constraint I)) (k j : Constraint I) :
    (equal (address ks k) (address ks j)).steps = 12 * ks.length.size + 2 := by
  simp only [equal, less_cost, address_width, max_self]
  omega

/-- Canonical input layout, with the two endpoints in original sign. -/
def indexedRow (B : ℕ) (ks : List (Constraint I)) (c : Constraint I) : Indexed :=
  let r := raw B false (band c)
  ⟨address ks (key c), r.lower, r.upper⟩

theorem decodeRows_spec (B : ℕ) (ks cs : List (Constraint I)) (k : Constraint I)
    (hk : k ∈ ks) :
    (decodeRows (address ks k) (cs.map (indexedRow B ks))).out = cs.map (row B k) ∧
    (decodeRows (address ks k) (cs.map (indexedRow B ks))).steps =
      cs.length * (12 * ks.length.size + 2) := by
  induction cs with
  | nil => simp [decodeRows]
  | cons c cs ih =>
    simp only [List.map_cons, decodeRows, ih.1, ih.2, List.length_cons]
    rw [show (indexedRow B ks c).address = address ks (key c) from rfl,
      match_out _ _ _ hk, match_steps]
    rw [Nat.succ_mul cs.length]
    exact ⟨rfl, Nat.add_comm _ _⟩

end Load

variable {I : Type} [DecidableEq I]

def bankIndexedRaw (B : ℕ) (ks : List (Constraint I)) (rs : List Load.Indexed) :=
  Load.engine B ks (fun k => Load.decodeRows (Load.address ks k) rs)

def bankIndexed (B : ℕ) (ks cs : List (Constraint I)) : Meter (Name I → Fraction) :=
  bankIndexedRaw B ks (cs.map (Load.indexedRow B ks))

theorem bankIndexed_spec (ks cs : List (Constraint I)) (cover : ∀ c ∈ cs, key c ∈ ks)
    {B : ℕ} (h : InputWidth B cs) :
    (bankIndexed B ks cs).out = (fun i => (Fraction.encode (pins cs i)).pad B) ∧
    (bankIndexed B ks cs).steps =
      ks.length * (cs.length * (12 * ks.length.size + 2) + loadCost B cs.length) := by
  unfold bankIndexed bankIndexedRaw
  apply Load.engine_spec ks cs cover h
  exact Load.decodeRows_spec B ks cs

assert_kernel_only Load.address_val
assert_kernel_only Load.address_width
assert_kernel_only Load.match_out
assert_kernel_only Load.match_steps
assert_kernel_only Load.decodeRows_spec
assert_kernel_only bankIndexed_spec

end TetraStereo.Combinatorics.Universal.Binary
