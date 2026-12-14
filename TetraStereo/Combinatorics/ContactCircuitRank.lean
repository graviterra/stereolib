import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import TetraStereo.KernelOnly

/-! # From maximal cells to a lower bound on hidden binary dimension

A nonzero product moment at a pair of maximal cells forces another
support covering the face. A family of one-coordinate changes, a shared
coordinate, a separating coordinate and an invisible direction give
independently recoverable choices. No dimension of the physical cube
occurs in the resulting bound.
-/

namespace TetraStereo.Combinatorics.ContactCircuitRank

open Finset
open scoped Classical
noncomputable section

variable {A B : Type*}

/-- The two exceptional cells contribute the same nonzero moment.
All other summands vanish unless their supports contain the face. -/
theorem face_witness [Fintype B] (s : B → Finset A) (v : Finset A) (i : A)
    (p q : B) (hpq : p ≠ q)
    (top : ∀ b, v ⊆ s b → b = p ∨ b = q)
    (f : B → ℤ) (total : ∑ b, f b = 0)
    (localize : ∀ b, f b ≠ 0 → v.erase i ⊆ s b)
    (matchPair : f p = f q) (nz : f p ≠ 0) :
    ∃ b, v.erase i ⊆ s b ∧ i ∉ s b := by
  by_contra! h
  have off (b : B) (hb : b ∉ ({p,q} : Finset B)) : f b = 0 := by
    by_contra ne
    have hh := localize b ne
    have sub : v ⊆ s b := by
      intro a ha
      by_cases hi : a = i
      · subst a
        exact h b hh
      · exact hh (mem_erase.mpr ⟨hi,ha⟩)
    exact hb (by simpa using top b sub)
  have eq : ∑ b ∈ ({p,q} : Finset B), f b = 0 :=
    (sum_subset (subset_univ _) (fun b _ hb => off b hb)).trans total
  rw [sum_insert (by simpa using hpq), sum_singleton, ← matchPair] at eq
  omega

/-- For a pair of weights r and -r the current signed sum is 2 s r.
Selecting arms to flip can contribute exactly v r for these v. -/
def selectable (s v : ℤ) : Prop :=
  v = 0 ∨ (s = 0 ∧ (v = 1 ∨ v = -1)) ∨ v = s ∨ v = 2*s

/-- A set of arms of signed sum zero must have even size. The selected
ordinary arms count modulo two as their signed coefficients. The extra
arm, when selected, contributes the negative of the target. -/
def parityRule [Fintype A] (r s : A → ℤ) (target extra : ℤ) : Prop :=
  ∀ v : A → ℤ, (∀ i, selectable (s i) (v i)) →
    (∑ i, v i * r i) = target → ((∑ i, v i) + extra) % 2 = 0

/-- Compare two representations j and k. The first can be reversed
while l stays fixed. A forbidden odd exchange needs two different
obstructions, one in each orientation. -/
theorem opposite_obstructions [Fintype A]
    (r j k l : A → ℤ) (target extra : ℤ)
    (small : ∀ i, (-1 ≤ j i ∧ j i ≤ 1) ∧ (-1 ≤ k i ∧ k i ≤ 1) ∧
      (-1 ≤ l i ∧ l i ≤ 1))
    (disj : ∀ i, j i = 0 ∨ l i = 0)
    (forward : parityRule r (fun i => j i + l i) target extra)
    (backward : parityRule r (fun i => -j i + l i) (-target) extra)
    (balance : ∑ i, (j i - k i) * r i = target)
    (odd : ((∑ i, (j i - k i)) + extra) % 2 = 1) :
    ∃ a b, a ≠ b ∧ l a ≠ 0 ∧ l b ≠ 0 ∧ k a = l a ∧ k b = -l b := by
  have pos : ¬ ∀ i, selectable (j i + l i) (j i - k i) := by
    intro h
    have even := forward (fun i => j i - k i) h balance
    exact one_ne_zero (odd.symm.trans even)
  have neg : ¬ ∀ i, selectable (-j i + l i) (-(j i - k i)) := by
    intro h
    have even := backward (fun i => -(j i - k i)) h (by
      simp only [neg_mul, sum_neg_distrib, balance])
    rw [sum_neg_distrib] at even
    omega
  obtain ⟨a,ha⟩ := not_forall.mp pos
  obtain ⟨b,hb⟩ := not_forall.mp neg
  have plus : l a ≠ 0 ∧ k a = l a := by
    have := small a
    have sep := disj a
    unfold selectable at ha
    omega
  have minus : l b ≠ 0 ∧ k b = -l b := by
    have := small b
    have sep := disj b
    unfold selectable at hb
    omega
  exact ⟨a,b,by rintro rfl; omega,plus.1,minus.1,plus.2,minus.2⟩

abbrev Bit := ZMod 2

variable {G I : Type*} [AddCommGroup G] [Fintype I]

def pick (b : Bit) (x : G) := if b = 0 then 0 else x

private theorem read_pick (e : G →+ Bit) (b : Bit) (x : G) :
    e (pick b x) = b * e x := by
  have bits : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
  rcases bits b with rfl | rfl <;> simp [pick]

private theorem decode (g : I → G) (e : G →+ Bit) (x : I → Bit) :
    e (∑ i, pick (x i) (g i)) = ∑ i, x i * e (g i) := by
  simp only [map_sum, read_pick]

/-- One bit per isolated direction, then a shared bit, a distinguishing
bit and an invisible bit. The last direction need only be nonzero. -/
theorem count_directions [Fintype G]
    (e : I → G →+ Bit) (shared different : G →+ Bit)
    (g : I → G) (v d p : G)
    (unit : ∀ i j, e i (g j) = if i = j then 1 else 0)
    (common : ∀ j, shared (g j) = 0)
    (sv : shared v = 1) (sd : shared d = 0)
    (ed : ∀ i, e i d = 0) (dd : different d = 1)
    (sp : shared p = 0) (ep : ∀ i, e i p = 0) (dp : different p = 0)
    (np : p ≠ 0) :
    2 ^ (Fintype.card I + 3) ≤ Fintype.card G := by
  let pack : (I → Bit) × Bit × Bit × Bit → G :=
    fun ⟨x,a,b,c⟩ => (∑ i, pick (x i) (g i)) + pick a v + pick b d + pick c p
  have inj : Function.Injective pack := by
    rintro ⟨x,a,b,c⟩ ⟨y,a',b',c'⟩ h
    change (∑ i, pick (x i) (g i)) + pick a v + pick b d + pick c p =
      (∑ i, pick (y i) (g i)) + pick a' v + pick b' d + pick c' p at h
    have ha := congrArg shared h
    simp [read_pick, common, sv, sd, sp] at ha
    subst a'
    have xy : x = y := by
      funext i
      have hi := congrArg (e i) h
      simpa [decode, read_pick, ed, ep, unit] using hi
    subst y
    have hb := congrArg different h
    simp [read_pick, dd, dp] at hb
    subst b'
    have hc : pick c p = pick c' p := add_left_cancel h
    have bits : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
    rcases bits c with rfl | rfl <;> rcases bits c' with rfl | rfl <;>
      simp_all [pick]
  have card := Fintype.card_le_of_injective pack inj
  simpa [Fintype.card_prod, Bit, ZMod.card, pow_add, Nat.mul_assoc] using card

/-- If a common support can be punctured in each of the specified
positions, and the two maxima differ, the count applies directly. -/
theorem circuit_bound [Fintype G]
    (e : I → G →+ Bit) (shared different : G →+ Bit)
    (v w p : G)
    (onV : ∀ i, e i v = 1) (onW : ∀ i, e i w = 1)
    (sv : shared v = 1) (sw : shared w = 1)
    (dv : different v = 1) (dw : different w = 0)
    (sp : shared p = 0) (ep : ∀ i, e i p = 0) (dp : different p = 0)
    (np : p ≠ 0)
    (faces : ∀ j, ∃ f, shared f = 1 ∧ ∀ i, e i f = if i = j then 0 else 1) :
    2 ^ (Fintype.card I + 3) ≤ Fintype.card G := by
  choose f hf hcoord using faces
  apply count_directions e shared different (fun j => v - f j) v (v - w) p
  · intro i j
    by_cases h : i = j <;> simp [onV, hcoord, h]
  · intro i
    simp [sv, hf]
  · exact sv
  · simp [sv, sw]
  · intro i
    simp [onV, onW]
  · simp [dv, dw]
  · exact sp
  · exact ep
  · exact dp
  · exact np

end
end TetraStereo.Combinatorics.ContactCircuitRank

assert_kernel_only TetraStereo.Combinatorics.ContactCircuitRank.face_witness
assert_kernel_only TetraStereo.Combinatorics.ContactCircuitRank.opposite_obstructions
assert_kernel_only TetraStereo.Combinatorics.ContactCircuitRank.count_directions
assert_kernel_only TetraStereo.Combinatorics.ContactCircuitRank.circuit_bound
