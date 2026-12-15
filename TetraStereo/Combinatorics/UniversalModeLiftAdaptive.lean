import TetraStereo.Combinatorics.UniversalModeLiftWindow

/-! # Reading one lag before choosing the final four positions

A fixed quartet cannot resolve the entire family. A single quartet
chosen from two alternatives by the antipodal lag does resolve it.
Even all the relative histograms on three positions fail together.
-/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift

/-- The first three positions are 0, 1 and 2. The antipodal disagreement
count determines the last offset before observing the new measurement. -/
def lastOffset (w : Nat) : Nat := if lag w 6 = 10 then 6 else 3

/-- Sum the two all-equal bins over the two directions. -/
def query (w : Nat) : Nat :=
  let d := decks w 1 2 (lastOffset w)
  d.1.headD 0 + d.2.headD 0

def answer (w : Nat) : Bool := query w == 2

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem choice_uses_profile {x y : Nat} (h : profile x = profile y) :
    lastOffset x = lastOffset y := by
  have h6 : lag x 6 = lag y 6 := by
    have q : some (lag x 6) = some (lag y 6) := congrArg (fun t : List Nat => t[5]?) h
    exact Option.some.inj q
  unfold lastOffset
  rw [h6]

theorem query_values :
    [83, 139, 107, 151, 179, 295, 283, 313].map query =
      [4, 2, 4, 2, 2, 0, 2, 0] := by decide +kernel

/-- Repeating the origin in the second slot stores the entire three-site
relative histogram with four empty bins. Here even the directions agree
in order, for every possible choice of both other offsets. -/
private def triple (a b : Nat) : Bool :=
  decks 107 0 a b == decks 151 0 a b

private theorem tripleCheck :
    (List.range 12).all (fun a => (List.range 12).all (triple a)) = true := by
  decide +kernel

theorem all_triples_fail :
    ∃ x y : Nat, x < 4096 ∧ y < 4096 ∧ canonical x ≠ canonical y ∧
      profile x = profile y ∧
      ∀ a b : Nat, a < 12 → b < 12 → decks x 0 a b = decks y 0 a b := by
  refine ⟨107, 151, by decide, by decide, by decide +kernel, by decide +kernel, ?_⟩
  intro a b ha hb
  have row := List.all_eq_true.mp tripleCheck a (List.mem_range.mpr ha)
  simpa only [triple, beq_iff_eq] using List.all_eq_true.mp row b (List.mem_range.mpr hb)

private def invariant (w : Nat) : Bool := query w == query (canonical w)

private def invariantBlock (i : Nat) := (List.range 256).all fun j => invariant (256*i+j)

private theorem invariantOK0 : invariantBlock 0 = true := by decide +kernel
private theorem invariantOK1 : invariantBlock 1 = true := by decide +kernel
private theorem invariantOK2 : invariantBlock 2 = true := by decide +kernel
private theorem invariantOK3 : invariantBlock 3 = true := by decide +kernel
private theorem invariantOK4 : invariantBlock 4 = true := by decide +kernel
private theorem invariantOK5 : invariantBlock 5 = true := by decide +kernel
private theorem invariantOK6 : invariantBlock 6 = true := by decide +kernel
private theorem invariantOK7 : invariantBlock 7 = true := by decide +kernel
private theorem invariantOK8 : invariantBlock 8 = true := by decide +kernel
private theorem invariantOK9 : invariantBlock 9 = true := by decide +kernel
private theorem invariantOK10 : invariantBlock 10 = true := by decide +kernel
private theorem invariantOK11 : invariantBlock 11 = true := by decide +kernel
private theorem invariantOK12 : invariantBlock 12 = true := by decide +kernel
private theorem invariantOK13 : invariantBlock 13 = true := by decide +kernel
private theorem invariantOK14 : invariantBlock 14 = true := by decide +kernel
private theorem invariantOK15 : invariantBlock 15 = true := by decide +kernel

private theorem invariantCheck : allWords invariant = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all invariantBlock = true
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    invariantOK0, invariantOK1, invariantOK2, invariantOK3, invariantOK4, invariantOK5,
    invariantOK6, invariantOK7, invariantOK8, invariantOK9, invariantOK10,
    invariantOK11, invariantOK12, invariantOK13, invariantOK14, invariantOK15]

theorem query_invariant {w : Nat} (h : w < 4096) :
    query w = query (canonical w) := by
  simpa only [invariant, beq_iff_eq] using word_spec invariantCheck h

theorem adaptive_resolves : Resolves answer := by
  apply sufficient
  · intro w hw
    unfold answer
    rw [query_invariant hw]
  · decide +kernel

assert_kernel_only choice_uses_profile
assert_kernel_only query_values
assert_kernel_only all_triples_fail
assert_kernel_only query_invariant
assert_kernel_only adaptive_resolves

end TetraStereo.Combinatorics.Universal.Mode.Lift
