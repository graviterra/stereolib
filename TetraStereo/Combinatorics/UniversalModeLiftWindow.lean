import TetraStereo.Combinatorics.UniversalModeLiftBit

/-! # The sharp size of one fixed set of offsets on a twelve-cell ring

At each origin compare the signs at specified offsets with that origin.
Pool over translations, retaining both directions as two histograms up to
interchange. The offsets are fixed in advance. The lower bound allows the
entire relative histogram for one set of at most four sites. The upper
bound needs one bit from one set of five sites. Both use the six lags.
-/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift

/-- Counts of 000, 001, ..., 111 for the three relative signs. -/
def bins (w a b c : Nat) : List Nat :=
  let x := w ^^^ turn w a
  let y := w ^^^ turn w b
  let z := w ^^^ turn w c
  let nx := x ^^^ 4095
  let ny := y ^^^ 4095
  let nz := z ^^^ 4095
  [weight (nx &&& ny &&& nz), weight (nx &&& ny &&& z),
   weight (nx &&& y &&& nz), weight (nx &&& y &&& z),
   weight (x &&& ny &&& nz), weight (x &&& ny &&& z),
   weight (x &&& y &&& nz), weight (x &&& y &&& z)]

def decks (w a b c : Nat) :=
  (bins w a b c, bins w (12-a) (12-b) (12-c))

def agrees (x y a b c : Nat) : Bool :=
  let u := decks x a b c
  let v := decks y a b c
  u == v || u == v.swap

/-- The origin is at 0. Sort the remaining offsets and allow repeats. -/
private def test (c : Nat) : Bool :=
  (List.range (c+1)).all fun b => (List.range (b+1)).all fun a =>
    agrees 107 151 a b c || agrees 283 313 a b c

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem c0 : test 0 = true := by decide +kernel
private theorem c1 : test 1 = true := by decide +kernel
private theorem c2 : test 2 = true := by decide +kernel
private theorem c3 : test 3 = true := by decide +kernel
private theorem c4 : test 4 = true := by decide +kernel
private theorem c5 : test 5 = true := by decide +kernel
private theorem c6 : test 6 = true := by decide +kernel
private theorem c7 : test 7 = true := by decide +kernel
private theorem c8 : test 8 = true := by decide +kernel
private theorem c9 : test 9 = true := by decide +kernel
private theorem c10 : test 10 = true := by decide +kernel
private theorem c11 : test 11 = true := by decide +kernel

private theorem checked : (List.range 12).all test = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11].all test = true
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]

/-- Even with all eight bins in each direction, a fixed quartet fails on
at least one pair. Fewer sites are covered by repeated offsets. -/
theorem four_fail {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) (hc : c < 12) :
    ∃ x y : Nat, x < 4096 ∧ y < 4096 ∧ profile x = profile y ∧
      canonical x ≠ canonical y ∧
      (decks x a b c = decks y a b c ∨ decks x a b c = (decks y a b c).swap) := by
  have H := List.all_eq_true.mp checked c (List.mem_range.mpr hc)
  have K := List.all_eq_true.mp H b (List.mem_range.mpr (Nat.lt_succ_of_le bc))
  have D := List.all_eq_true.mp K a (List.mem_range.mpr (Nat.lt_succ_of_le ab))
  simp only [agrees, Bool.or_eq_true, beq_iff_eq] at D
  rcases D with left | right
  · exact ⟨107, 151, by decide, by decide, by decide +kernel, by decide +kernel, left⟩
  · exact ⟨283, 313, by decide, by decide, by decide +kernel, by decide +kernel, right⟩

/-- Count translations of {0,1,2,5,6} with all five signs equal, in both
directions. There are 24 oriented tests, each recorded at its origin. -/
def five (w : Nat) : Nat :=
  let same := fun k => (w ^^^ turn w k) ^^^ 4095
  weight (same 1 &&& same 2 &&& same 5 &&& same 6) +
    weight (same 11 &&& same 10 &&& same 7 &&& same 6)

def fiveBit (w : Nat) : Bool := five w == 1 || five w == 2

theorem five_values :
    [83, 139, 107, 151, 179, 295, 283, 313].map five =
      [1, 3, 0, 1, 1, 0, 2, 0] := by decide +kernel

private def unchanged (w : Nat) : Bool := five w == five (canonical w)

private def unchangedBlock (i : Nat) := (List.range 256).all fun j => unchanged (256*i+j)

private theorem unchangedOK0 : unchangedBlock 0 = true := by decide +kernel
private theorem unchangedOK1 : unchangedBlock 1 = true := by decide +kernel
private theorem unchangedOK2 : unchangedBlock 2 = true := by decide +kernel
private theorem unchangedOK3 : unchangedBlock 3 = true := by decide +kernel
private theorem unchangedOK4 : unchangedBlock 4 = true := by decide +kernel
private theorem unchangedOK5 : unchangedBlock 5 = true := by decide +kernel
private theorem unchangedOK6 : unchangedBlock 6 = true := by decide +kernel
private theorem unchangedOK7 : unchangedBlock 7 = true := by decide +kernel
private theorem unchangedOK8 : unchangedBlock 8 = true := by decide +kernel
private theorem unchangedOK9 : unchangedBlock 9 = true := by decide +kernel
private theorem unchangedOK10 : unchangedBlock 10 = true := by decide +kernel
private theorem unchangedOK11 : unchangedBlock 11 = true := by decide +kernel
private theorem unchangedOK12 : unchangedBlock 12 = true := by decide +kernel
private theorem unchangedOK13 : unchangedBlock 13 = true := by decide +kernel
private theorem unchangedOK14 : unchangedBlock 14 = true := by decide +kernel
private theorem unchangedOK15 : unchangedBlock 15 = true := by decide +kernel

private theorem unchangedCheck : allWords unchanged = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all unchangedBlock = true
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    unchangedOK0, unchangedOK1, unchangedOK2, unchangedOK3, unchangedOK4, unchangedOK5,
    unchangedOK6, unchangedOK7, unchangedOK8, unchangedOK9, unchangedOK10,
    unchangedOK11, unchangedOK12, unchangedOK13, unchangedOK14, unchangedOK15]

theorem five_invariant {w : Nat} (h : w < 4096) :
    five w = five (canonical w) := by
  simpa only [unchanged, beq_iff_eq] using word_spec unchangedCheck h

theorem five_resolves : Resolves fiveBit := by
  apply sufficient
  · intro w hw
    unfold fiveBit
    rw [five_invariant hw]
  · decide +kernel

assert_kernel_only four_fail
assert_kernel_only five_values
assert_kernel_only five_invariant
assert_kernel_only five_resolves

end TetraStereo.Combinatorics.Universal.Mode.Lift
