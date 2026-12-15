import TetraStereo.Combinatorics.HexagonOrbitGrid

/-!
# The seven-bit mask is a complete invariant of ideal placements

This calculation concerns the full family of ideal placements before
testing for coincidences or intersections. It also relates the five
prescribed hands on spatial sites to the exact finite release filter.
-/

namespace TetraStereo.Combinatorics.HexagonOrbit

open TetraStereo.Combinatorics.HexagonStrip
open TetraStereo.Combinatorics.HexagonEnumeration

private def pack (a b c d e f g : Bool) :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat + 64*g.toNat

set_option maxHeartbeats 3000000 in
private theorem unpack : ∀ a b c d e f g : Bool, let n := pack a b c d e f g
    n < 128 ∧ turn n 0 = a ∧ turn n 1 = b ∧ turn n 2 = c ∧ turn n 3 = d ∧
    turn n 4 = e ∧ turn n 5 = f ∧ turn n 6 = g := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem repack : ∀ m : Fin 128,
    pack (turn m 0) (turn m 1) (turn m 2) (turn m 3) (turn m 4) (turn m 5) (turn m 6) =
    m.val := by decide +kernel

noncomputable section

namespace Pose

def mask (p : Pose) : Fin 128 :=
  ⟨pack (p.readBit 0) (p.readBit 1) (p.readBit 2) (p.readBit 3)
      (p.readBit 4) (p.readBit 5) (p.readBit 6),
    (unpack _ _ _ _ _ _ _).1⟩

theorem bit_eq_turn (p : Pose) (j : ℕ) (hj : j < 7) :
    p.readBit j = turn p.mask j := by
  obtain ⟨_,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := unpack (p.readBit 0) (p.readBit 1) (p.readBit 2)
    (p.readBit 3) (p.readBit 4) (p.readBit 5) (p.readBit 6)
  symm
  interval_cases j <;> assumption

theorem hand_turn (p : Pose) (i : ℕ) (hi : i < 5) :
    hand p.A p.X i = turn p.mask (i+1) :=
  (p.internal i hi).symm.trans (p.bit_eq_turn _ (by omega))

theorem sample_mask (m : Fin 128) : (sample m).mask = m := by
  apply Fin.ext
  simp only [mask, sample_bit m 0 (by decide), sample_bit m 1 (by decide),
    sample_bit m 2 (by decide), sample_bit m 3 (by decide),
    sample_bit m 4 (by decide), sample_bit m 5 (by decide), sample_bit m 6 (by decide)]
  exact repack m

theorem mask_eq_iff {p q : Pose} : p.mask = q.mask ↔ p.Congruent q := by
  rw [←same_iff_congruent]
  constructor
  · intro he j hj
    rw [p.bit_eq_turn j hj, q.bit_eq_turn j hj, he]
  · intro h
    apply Fin.ext
    simp only [mask, h 0 (by decide), h 1 (by decide), h 2 (by decide),
      h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide)]

theorem represented (p : Pose) : p.Congruent (sample p.mask) :=
  mask_eq_iff.mp (sample_mask p.mask).symm

/-- With release index zero all five signs are fixed. Positive indices
are one-based, so that e.g. 1 releases the hand at the first interior rung. -/
def pinned (p : Pose) (r : ℕ) : Prop :=
  ∀ i : ℕ, i < 5 → i+1 ≠ r → hand p.A p.X i = decide (1 ≤ i ∧ i ≤ 3)

theorem pinned_iff (p : Pose) (r : ℕ) : p.pinned r ↔ request p.mask r = true := by
  have e : p.pinned r ↔
      (r = 1 ∨ turn p.mask 1 = false) ∧ (r = 2 ∨ turn p.mask 2 = true) ∧
      (r = 3 ∨ turn p.mask 3 = true) ∧ (r = 4 ∨ turn p.mask 4 = true) ∧
      (r = 5 ∨ turn p.mask 5 = false) := by
    constructor
    · intro h
      refine ⟨?_,?_,?_,?_,?_⟩
      · exact or_iff_not_imp_left.mpr fun hn =>
          (p.hand_turn 0 (by decide)).symm.trans (h 0 (by decide) (Ne.symm hn))
      · exact or_iff_not_imp_left.mpr fun hn =>
          (p.hand_turn 1 (by decide)).symm.trans (h 1 (by decide) (Ne.symm hn))
      · exact or_iff_not_imp_left.mpr fun hn =>
          (p.hand_turn 2 (by decide)).symm.trans (h 2 (by decide) (Ne.symm hn))
      · exact or_iff_not_imp_left.mpr fun hn =>
          (p.hand_turn 3 (by decide)).symm.trans (h 3 (by decide) (Ne.symm hn))
      · exact or_iff_not_imp_left.mpr fun hn =>
          (p.hand_turn 4 (by decide)).symm.trans (h 4 (by decide) (Ne.symm hn))
    · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩ i hi hne
      rw [p.hand_turn i hi]
      interval_cases i
      · exact h₁.resolve_left (Ne.symm hne)
      · exact h₂.resolve_left (Ne.symm hne)
      · exact h₃.resolve_left (Ne.symm hne)
      · exact h₄.resolve_left (Ne.symm hne)
      · exact h₅.resolve_left (Ne.symm hne)
  rw [e]
  simp only [request, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', and_assoc]

assert_kernel_only mask_eq_iff
assert_kernel_only represented
assert_kernel_only pinned_iff

end Pose

end

end TetraStereo.Combinatorics.HexagonOrbit
