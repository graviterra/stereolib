import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # A cubic hand invariant for the fifteen pairs of six letters

The upper triangle holds one sign per unordered pair. Reversing a pair
negates its sign. Pulling the entries back by a permutation contributes
a further *common* factor equal to the permutation sign. The two changes
cancel in the Pfaffian, whereas mirroring the entries negates it.

We work over the integers to retain the parity of the fifteen terms.
No graph realization or choice of local orders is assumed here.
-/

namespace TetraStereo.Combinatorics.TournamentHand

open Equiv

abbrev Entries := Fin 6 → Fin 6 → ℤ

def Skew (x : Entries) : Prop := ∀ i j, x j i = -x i j

def Signs (x : Entries) : Prop := ∀ i j, i < j → x i j = 1 ∨ x i j = -1

/-- Pull the values at the image pairs back into source order. -/
def transport (g : Perm (Fin 6)) (x : Entries) : Entries :=
  fun i j => (Perm.sign g : ℤ) * x (g i) (g j)

def mirror (x : Entries) : Entries := fun i j => -x i j

private def four (x : Entries) (a b c d : Fin 6) : ℤ :=
  x a b * x c d - x a c * x b d + x a d * x b c

private def six (x : Entries) (a b c d e f : Fin 6) : ℤ :=
  x a b * four x c d e f - x a c * four x b d e f +
  x a d * four x b c e f - x a e * four x b c d f +
  x a f * four x b c d e

/-- Expand along the first letter, with three matchings of each remaining four. -/
def pfaffian (x : Entries) : ℤ := six x 0 1 2 3 4 5

theorem pfaffian_mirror (x : Entries) : pfaffian (mirror x) = -pfaffian x := by
  unfold pfaffian six four mirror
  ring

private theorem adjacent (k : Fin 5) (x : Entries) (hx : Skew x) :
    pfaffian (fun i j => x (swap k.castSucc k.succ i) (swap k.castSucc k.succ j)) =
      -pfaffian x := by
  fin_cases k
  · change six x 1 0 2 3 4 5 = -pfaffian x
    unfold pfaffian six four
    rw [hx 0 1]
    ring
  · change six x 0 2 1 3 4 5 = -pfaffian x
    unfold pfaffian six four
    rw [hx 1 2]
    ring
  · change six x 0 1 3 2 4 5 = -pfaffian x
    unfold pfaffian six four
    rw [hx 2 3]
    ring
  · change six x 0 1 2 4 3 5 = -pfaffian x
    unfold pfaffian six four
    rw [hx 3 4]
    ring
  · change six x 0 1 2 3 5 4 = -pfaffian x
    unfold pfaffian six four
    rw [hx 4 5]
    ring

/-- Ordinary simultaneous reindexing of the rows and columns is alternating. -/
theorem pfaffian_permute (g : Perm (Fin 6)) (x : Entries) (hx : Skew x) :
    pfaffian (fun i j => x (g i) (g j)) = (Perm.sign g : ℤ) * pfaffian x := by
  have hg : g ∈ Submonoid.closure (Set.range fun k : Fin 5 => swap k.castSucc k.succ) :=
    by rw [Perm.mclosure_swap_castSucc_succ]; exact Submonoid.mem_top _
  revert x
  induction hg using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨k, rfl⟩ := h
    intro x hx
    rw [adjacent k x hx, Perm.sign_swap k.castSucc_lt_succ.ne]
    simp
  | one => intro x _; simp
  | mul g h _ _ ig ih =>
    intro x hx
    have hs : Skew (fun i j => x (g i) (g j)) := fun i j => hx (g i) (g j)
    simp only [Perm.mul_apply, ih _ hs, ig x hx, map_mul, Units.val_mul]
    ring

/-- The permutation sign occurs once from reindexing and three times from
the entries. This gives invariance for every element of the symmetric group. -/
theorem pfaffian_transport (g : Perm (Fin 6)) (x : Entries) (hx : Skew x) :
    pfaffian (transport g x) = pfaffian x := by
  have h := pfaffian_permute g x hx
  unfold transport
  rcases Int.units_eq_one_or (Perm.sign g) with e | e
  · simpa [e] using h
  · simp [e] at h ⊢
    change pfaffian (mirror (fun i j => x (g i) (g j))) = _
    rw [pfaffian_mirror, h, neg_neg]

/-- Only the fifteen upper-triangular signs are needed for oddness. -/
theorem pfaffian_odd (x : Entries) (hs : Signs x) : Odd (pfaffian x) := by
  have entry (i j : Fin 6) (h : i < j) : Odd (x i j) := by
    rcases hs i j h with e | e <;> simp [e]
  unfold pfaffian six four
  repeat' first | apply Even.add_odd | apply Odd.sub_odd | apply Odd.mul
                | exact entry _ _ (by decide)

theorem pfaffian_ne_zero (x : Entries) (hs : Signs x) : pfaffian x ≠ 0 := by
  obtain ⟨w, hw⟩ := pfaffian_odd x hs
  omega

/-- Even agreement restricted to increasing pairs would force the invariant
to equal its negative, impossible for an odd integer. -/
theorem no_mirror (g : Perm (Fin 6)) (x : Entries) (hx : Skew x) (hs : Signs x) :
    ¬ ∀ i j, i < j → transport g x i j = mirror x i j := by
  intro h
  have e : pfaffian (transport g x) = pfaffian (mirror x) := by
    unfold pfaffian six four
    simp (disch := decide) only [h]
  rw [pfaffian_transport g x hx, pfaffian_mirror] at e
  exact pfaffian_ne_zero x hs (by omega)

assert_kernel_only TetraStereo.Combinatorics.TournamentHand.pfaffian_permute
assert_kernel_only TetraStereo.Combinatorics.TournamentHand.pfaffian_transport
assert_kernel_only TetraStereo.Combinatorics.TournamentHand.pfaffian_mirror
assert_kernel_only TetraStereo.Combinatorics.TournamentHand.pfaffian_odd
assert_kernel_only TetraStereo.Combinatorics.TournamentHand.pfaffian_ne_zero
assert_kernel_only TetraStereo.Combinatorics.TournamentHand.no_mirror

end TetraStereo.Combinatorics.TournamentHand
