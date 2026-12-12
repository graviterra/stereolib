import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.MapFold
import TetraStereo.KernelOnly

/-! # First distinguishing window after uniform spacing

A multiset of rooted traces represents the directed walks to be counted.
For a cycle take one trace per starting site and traversal direction. Each
dilated starting site in that direction has a unique offset to its first
original site. The buffer may be an ordinary member of the alphabet. -/

namespace TetraStereo.Combinatorics.CyclicWindowDilation

variable {α : Type*}

def deck (A : Multiset (ℕ → α)) (w : ℕ) : Multiset (Fin w → α) :=
  A.map (fun f i => f i.val)

/-- The first original site occurs at offset p; subsequent sites occur every k. -/
def phase (buffer : α) (A : Multiset (ℕ → α)) (k p w : ℕ) : Multiset (Fin w → α) :=
  A.map (fun f i => if p ≤ i.val ∧ (i.val-p) % k = 0 then f ((i.val-p)/k) else buffer)

/-- At positive spacing k there are k phases, including phase zero. -/
def dilatedDeck (buffer : α) (A : Multiset (ℕ → α)) (k w : ℕ) : Multiset (Fin w → α) :=
  phase buffer A k 0 w + ∑ j ∈ Finset.range (k-1), phase buffer A k (j+1) w

private theorem phase_factors (buffer : α) (A : Multiset (ℕ → α)) {k p w r : ℕ}
    (hk : 0 < k) (bound : w ≤ k*r+p) :
    phase buffer A k p w = (deck A r).map (fun f (i : Fin w) =>
      if p ≤ i.val ∧ (i.val-p) % k = 0 then
        if h : (i.val-p)/k < r then f ⟨_,h⟩ else buffer else buffer) := by
  rw [deck, Multiset.map_map]
  unfold phase
  congr 1
  funext f i
  simp only [Function.comp_apply]
  split_ifs with c h
  · rfl
  · exfalso
    apply h
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    rw [Nat.mul_comm r k]
    have := i.isLt
    omega
  · rfl

private theorem phase_eq (buffer : α) {A B : Multiset (ℕ → α)} {k p w r : ℕ}
    (hk : 0 < k) (bound : w ≤ k*r+p) (h : deck A r = deck B r) :
    phase buffer A k p w = phase buffer B k p w := by
  rw [phase_factors buffer A hk bound, phase_factors buffer B hk bound, h]

/-- At widths through kr, each phase reads at most r original symbols. -/
theorem equal_through (buffer : α) {A B : Multiset (ℕ → α)} {k r w : ℕ}
    (hk : 0 < k) (bound : w ≤ k*r) (h : deck A r = deck B r) :
    dilatedDeck buffer A k w = dilatedDeck buffer B k w := by
  unfold dilatedDeck
  congr 1
  · exact phase_eq buffer hk (by omega) h
  · exact Finset.sum_congr rfl (fun j _ => phase_eq buffer hk (by omega) h)

/-- Sampling the zero phase every k characters recovers each full source word. -/
private theorem recover_zero_phase (buffer : α) (A : Multiset (ℕ → α)) {k r : ℕ}
    (hk : 0 < k) :
    (phase buffer A k 0 (k*r+1)).map (fun f (i : Fin (r+1)) =>
      f ⟨k*i.val, Nat.lt_succ_of_le (Nat.mul_le_mul_left k (Nat.le_of_lt_succ i.isLt))⟩) =
      deck A (r+1) := by
  rw [phase, Multiset.map_map, deck]
  congr 1
  funext f i
  simp [Nat.mul_div_cancel_left _ hk]

/-- If the source decks agree at r, equality at the next dilated width
is equivalent to equality at source width r+1. The proof cancels the
common phase contributions without requiring disjoint word supports. -/
theorem critical_width_iff (buffer : α) {A B : Multiset (ℕ → α)} {k r : ℕ}
    (hk : 0 < k) (h : deck A r = deck B r) :
    dilatedDeck buffer A k (k*r+1) = dilatedDeck buffer B k (k*r+1) ↔
      deck A (r+1) = deck B (r+1) := by
  have tailEq : (∑ j ∈ Finset.range (k-1), phase buffer A k (j+1) (k*r+1)) =
      ∑ j ∈ Finset.range (k-1), phase buffer B k (j+1) (k*r+1) :=
    Finset.sum_congr rfl (fun j _ => phase_eq buffer hk (by omega) h)
  unfold dilatedDeck
  rw [tailEq, add_left_inj]
  constructor
  · intro hz
    rw [← recover_zero_phase buffer A hk, hz, recover_zero_phase buffer B hk]
  · intro hn
    exact phase_eq buffer hk (by rw [Nat.mul_succ]; omega) hn

assert_kernel_only TetraStereo.Combinatorics.CyclicWindowDilation.equal_through
assert_kernel_only TetraStereo.Combinatorics.CyclicWindowDilation.critical_width_iff

end TetraStereo.Combinatorics.CyclicWindowDilation
