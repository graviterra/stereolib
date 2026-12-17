import Mathlib.SetTheory.Cardinal.Finite
import TetraStereo.Combinatorics.UniversalMolResonanceReadPanel

/-!
# Spin singlets on arbitrary bipartite perfect matchings

Both sides have sites indexed by I. The right site i is paired to the
left site P i. Right spins use the complemented bit convention so that
opposite physical spins have equal stored bits. Each product of oriented
singlets has the same sign rule on its support. Division by the number of
left strings normalizes matrix elements.

This is a restricted spin model. Electronic amplitudes, energies and
instrument readings of actual molecules need independent evidence.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin

open Equiv Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Compatible strings are constant on the components obtained by
contracting the right sites of the superposed matchings. -/
def link (P Q : Perm I) (j k : I) := ∃ i, j = P i ∧ k = Q i

def colorings (P Q : Perm I) :
    {z : I → Bool // z ∘ P = z ∘ Q} ≃ (Quot (link P Q) → Bool) where
  toFun z := Quot.lift z.val (by
    rintro _ _ ⟨i,rfl,rfl⟩
    exact congrFun z.property i)
  invFun f := ⟨fun i => f (Quot.mk _ i),
    funext fun i => congrArg f (Quot.sound (show link P Q (P i) (Q i) from ⟨i,rfl,rfl⟩))⟩
  left_inv z := rfl
  right_inv f := funext fun q => Quot.inductionOn q fun _ => rfl

def amp (P : Perm I) (z w : I → Bool) : ℝ :=
  if w = z ∘ P then (-1 : ℝ) ^ (univ.filter fun i => z i).card else 0

/-- Matrix element of any observable diagonal in the spin string basis. -/
def entry (P Q : Perm I) (f : (I → Bool) → (I → Bool) → ℝ) : ℝ :=
  (∑ z, ∑ w, amp P z w * amp Q z w * f z w) / Fintype.card (I → Bool)

def overlap (P Q : Perm I) := entry P Q fun _ _ => 1

theorem entry_eq (P Q : Perm I) (f : (I → Bool) → (I → Bool) → ℝ) :
    entry P Q f =
      (∑ z : I → Bool, if z ∘ P = z ∘ Q then f z (z ∘ P) else 0) /
        Fintype.card (I → Bool) := by
  unfold entry
  congr 1
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (z ∘ P)]
  · by_cases h : z ∘ P = z ∘ Q
    · simp [amp,h,← mul_pow]
    simp [amp,h]
  · intro w _ hw
    simp [amp,hw]
  simp

theorem overlap_components (P Q : Perm I) :
    overlap P Q = (2:ℝ)^Nat.card (Quot (link P Q)) / 2^Nat.card I := by
  rw [overlap, entry_eq, sum_boole]
  have card : (univ.filter (fun z : I → Bool => z ∘ P = z ∘ Q)).card =
      2 ^ Nat.card (Quot (link P Q)) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (colorings P Q), Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
  rw [card, ← Nat.card_eq_fintype_card, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  norm_cast

theorem overlap_self (P : Perm I) : overlap P P = 1 := by
  rw [overlap, entry_eq]
  simp

/-- Test opposite spins for the edge from right i to left j. -/
def opposite (i j : I) (z w : I → Bool) : ℝ := if w i = z j then 1 else 0

theorem attached (P Q : Perm I) (i : I) :
    entry P Q (opposite i (P i)) = overlap P Q := by
  simp [overlap, entry_eq, opposite]

theorem entry_comm (P Q : Perm I) (f : (I → Bool) → (I → Bool) → ℝ) :
    entry P Q f = entry Q P f := by
  simp only [entry, mul_comm (amp P _ _) (amp Q _ _)]

private def flip (j : I) (z : I → Bool) (k : I) := if k = j then !(z j) else z k

omit [Fintype I] in
private theorem flip_involutive (j : I) : Function.Involutive (flip j) := by
  intro z
  ext k
  by_cases h : k = j <;> simp [flip,h]

theorem unattached (P : Perm I) (i j : I) (h : P i ≠ j) :
    entry P P (opposite i j) = 1/2 := by
  let g := fun z : I → Bool => opposite i j z (z ∘ P)
  have swap : ∑ z, g (flip j z) = ∑ z, g z :=
    Equiv.sum_comp (flip_involutive j).toPerm g
  have complement (z : I → Bool) : g (flip j z) + g z = 1 := by
    simp only [g, opposite, Function.comp_apply, flip, if_neg h, if_true]
    have identity (a b : Bool) : ((if a = !b then (1:ℝ) else 0) + if a = b then 1 else 0) = 1 := by
      cases a <;> cases b <;> norm_num
    exact identity (z (P i)) (z j)
  have count : (∑ z, g (flip j z)) + ∑ z, g z = (Fintype.card (I → Bool) : ℝ) := by
    rw [← sum_add_distrib]
    simp [complement]
  rw [swap] at count
  rw [entry_eq, div_eq_iff (by exact_mod_cast Fintype.card_pos.ne' : (Fintype.card (I → Bool) : ℝ) ≠ 0)]
  simp only [if_true]
  change (∑ z, g z) = _
  linarith only [count]

theorem overlap_bounds (P Q : Perm I) (i : I) (h : P i ≠ Q i) :
    0 < overlap P Q ∧ overlap P Q ≤ 1/2 := by
  constructor
  · rw [overlap_components]
    positivity
  rw [← unattached P i (Q i) h, overlap, entry_eq, entry_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum (fun z _ => ?_)
  simp only [opposite, Function.comp_apply, if_true]
  by_cases c : z ∘ P = z ∘ Q
  · simp [c, show z (P i) = z (Q i) from congrFun c i]
  simp [c]
  split <;> norm_num

/-- The two candidate partners of one right site give two local readings. -/
def panel (P Q : Perm I) (i : I) (k : Bool) : Probe ℝ :=
  let f := opposite i (if k then Q i else P i)
  ⟨entry P P f, entry P Q f, entry Q Q f⟩

theorem panel_eq (P Q : Perm I) (i : I) (h : P i ≠ Q i) :
    panel P Q i false = ⟨1,overlap P Q,1/2⟩ ∧
    panel P Q i true = ⟨1/2,overlap P Q,1⟩ := by
  have cross : entry P Q (opposite i (Q i)) = overlap P Q := by
    rw [entry_comm, attached, overlap, overlap, entry_comm]
  simp [panel, attached, overlap_self, cross, unattached P i _ h, unattached Q i _ h.symm]

/-- Two joint observations distinguish every genuine real superposition
from every statistical mixture of the same two matching states. -/
theorem distinguish (P Q : Perm I) (i : I) (h : P i ≠ Q i)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ¬ Matches (overlap P Q) (panel P Q i) x y := by
  obtain ⟨pos,le⟩ := overlap_bounds P Q i h
  have hs : |overlap P Q| < 1 := by rw [abs_of_pos pos]; linarith
  apply pair_separates hs _ false true _ hx hy
  rw [(panel_eq P Q i h).1, (panel_eq P Q i h).2]
  dsimp only [Probe.residual, Probe.delta]
  intro e
  linarith only [pos,e]

assert_kernel_only entry_eq
assert_kernel_only overlap_components
assert_kernel_only overlap_self
assert_kernel_only panel_eq
assert_kernel_only distinguish
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin
