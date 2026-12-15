import TetraStereo.Combinatorics.UniversalModeLiftClasses

/-! # One extra bit resolves the twelve-cell ambiguity

The input is a binary word. The extra measurement is an explicit arithmetic
function of that word. Its identification with the number of edges between
degree 183 and degree 192 in the ideal proximity graph is checked separately
against the exact distance templates. No chemical premises are built into
the theorem.
-/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift

/-- A side measurement identifies the word up to the allowed symmetries. -/
def Resolves (f : Nat → Bool) : Prop :=
  ∀ x y : Nat, x < 4096 → y < 4096 →
    (profile x = profile y ∧ f x = f y ↔ canonical x = canonical y)

/-- A symmetry-invariant measurement only needs to separate the tied pairs. -/
theorem sufficient (f : Nat → Bool)
    (inv : ∀ w : Nat, w < 4096 → f w = f (canonical w))
    (sep : reps.all (fun w => w == mate w || f w != f (mate w)) = true) :
    Resolves f := by
  intro x y hx hy
  rw [all_ties hx hy, inv x hx, inv y hy]
  constructor
  · rintro ⟨e | e, same⟩
    · exact e
    · have s := List.all_eq_true.mp sep _ (normalize hx).1
      rw [Bool.or_eq_true, beq_iff_eq, e] at s
      rcases s with h | h
      · exact h
      · simp [same] at h
  · intro e
    exact ⟨Or.inl e, congrArg f e⟩

theorem profile_insufficient : ∃ x y : Nat, x < 4096 ∧ y < 4096 ∧
    profile x = profile y ∧ canonical x ≠ canonical y := by
  exact ⟨83, 139, by decide +kernel⟩

/-- Each bit of a mask represents one cell. The masks p, a, b, c pick
the role with degree 192 and the three contributions (2, 2, 1) to the
population with degree 183. Subtract exclusions at offsets 5, 6 and 7. -/
def edgeCount (w : Nat) : Nat :=
  let u := turn w 5
  let v := turn w 7
  let p := u ^^^ v
  let a := w ^^^ turn w 6
  let b := u ^^^ turn w 8
  let c := (w ^^^ u) &&& (w ^^^ v)
  let total := 2 * weight a + 2 * weight b + weight c
  let atSix := 2 * weight (p &&& turn a 6) + 2 * weight (p &&& turn b 6) +
    weight (p &&& turn c 6)
  let atFive := weight (p &&& turn a 5) + 2 * weight (p &&& turn b 5) +
    weight (p &&& (w ^^^ u) &&& turn c 5)
  let atSeven := weight (p &&& turn a 7) + weight (p &&& (w ^^^ v) &&& turn c 7)
  weight p * total - (atSix + atFive + atSeven)

def edgeBit (w : Nat) : Bool := (edgeCount w / 2) % 2 == 1

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem edge_values :
    [83, 139, 107, 151, 179, 295, 283, 313].map edgeCount =
      [112, 114, 136, 134, 170, 172, 220, 230] := by decide +kernel

private def stable (w : Nat) : Bool := edgeCount w == edgeCount (canonical w)

private def stableBlock (i : Nat) := (List.range 256).all fun j => stable (256*i+j)

private theorem stableOK0 : stableBlock 0 = true := by decide +kernel
private theorem stableOK1 : stableBlock 1 = true := by decide +kernel
private theorem stableOK2 : stableBlock 2 = true := by decide +kernel
private theorem stableOK3 : stableBlock 3 = true := by decide +kernel
private theorem stableOK4 : stableBlock 4 = true := by decide +kernel
private theorem stableOK5 : stableBlock 5 = true := by decide +kernel
private theorem stableOK6 : stableBlock 6 = true := by decide +kernel
private theorem stableOK7 : stableBlock 7 = true := by decide +kernel
private theorem stableOK8 : stableBlock 8 = true := by decide +kernel
private theorem stableOK9 : stableBlock 9 = true := by decide +kernel
private theorem stableOK10 : stableBlock 10 = true := by decide +kernel
private theorem stableOK11 : stableBlock 11 = true := by decide +kernel
private theorem stableOK12 : stableBlock 12 = true := by decide +kernel
private theorem stableOK13 : stableBlock 13 = true := by decide +kernel
private theorem stableOK14 : stableBlock 14 = true := by decide +kernel
private theorem stableOK15 : stableBlock 15 = true := by decide +kernel

private theorem stableCheck : allWords stable = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all stableBlock = true
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    stableOK0, stableOK1, stableOK2, stableOK3, stableOK4, stableOK5, stableOK6, stableOK7,
    stableOK8, stableOK9, stableOK10, stableOK11, stableOK12, stableOK13, stableOK14, stableOK15]

theorem edge_invariant {w : Nat} (h : w < 4096) :
    edgeCount w = edgeCount (canonical w) := by
  simpa only [stable, beq_iff_eq] using word_spec stableCheck h

theorem edge_bit_resolves : Resolves edgeBit := by
  apply sufficient
  · intro w hw
    unfold edgeBit
    rw [edge_invariant hw]
  · decide +kernel

assert_kernel_only sufficient
assert_kernel_only profile_insufficient
assert_kernel_only edge_values
assert_kernel_only edge_invariant
assert_kernel_only edge_bit_resolves

end TetraStereo.Combinatorics.Universal.Mode.Lift
