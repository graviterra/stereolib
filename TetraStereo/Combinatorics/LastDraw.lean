import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # The discrepancy at the last draw

All weights are unnormalized integers. A row corresponds to one relabelling
and a column to one ordered outcome. In a draw without replacement the
individuals must be distinct, but their observed labels may repeat.

The cancellation of the contributions from fewer distinct individuals and
the total number of permutations per row are hypotheses. Disjointness of
the remaining contributions follows from separation of the profiles.
-/

namespace TetraStereo.Combinatorics.LastDraw

variable {I G X : Type*} [Fintype I]

/-- Number of assignments of distinct individuals to a fixed ordered outcome
with label multiplicities `m` in a population with counts `p`. -/
def falling (p m : I → ℕ) : ℕ := ∏ i, (p i).descFactorial (m i)

/-- At full population size a nonzero count requires exact agreement of
the profiles, including at labels of zero multiplicity. -/
theorem falling_ne_zero_iff (p m : I → ℕ) (total : ∑ i, p i = ∑ i, m i) :
    falling p m ≠ 0 ↔ p = m := by
  constructor
  · intro nz
    unfold falling at nz
    have le : ∀ i ∈ Finset.univ, m i ≤ p i := by
      intro i hi
      have good := (Finset.prod_ne_zero_iff.mp nz) i hi
      exact le_of_not_gt (fun lt => good (Nat.descFactorial_eq_zero_iff_lt.mpr lt))
    funext i
    exact ((Finset.sum_eq_sum_iff_of_le le).mp total.symm i (Finset.mem_univ i)).symm
  · rintro rfl
    unfold falling
    simp only [Nat.descFactorial_self]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.factorial_ne_zero _)

/-- The full-size count is the product of local factorials exactly at
the matching profile. At every other profile it vanishes. -/
theorem falling_full (p m : I → ℕ) (total : ∑ i, p i = ∑ i, m i) :
    (falling p m = (∏ i, (m i).factorial) ↔ p = m) ∧
    (p ≠ m → falling p m = 0) := by
  have nz := falling_ne_zero_iff p m total
  constructor
  · constructor
    · intro h
      apply nz.mp
      rw [h]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.factorial_ne_zero _)
    · rintro rfl
      simp only [falling, Nat.descFactorial_self]
  · intro ne
    by_contra h
    exact ne (nz.mp h)

/-- Sum over maps, retaining repetitions when several maps induce the same
profile. -/
def distinctCount (maps : Finset G) (p : G → I → ℕ) (m : I → ℕ) : ℕ :=
  ∑ g ∈ maps, falling (p g) m

/-- Two disjoint families of full profiles cannot give the same ordered
outcome positive weight without replacement. -/
theorem disjoint_counts (maps : Finset G) (p q : G → I → ℕ) (m : I → ℕ)
    (left : ∀ g ∈ maps, ∑ i, p g i = ∑ i, m i)
    (right : ∀ h ∈ maps, ∑ i, q h i = ∑ i, m i)
    (apart : ∀ g ∈ maps, ∀ h ∈ maps, p g ≠ q h) :
    distinctCount maps p m = 0 ∨ distinctCount maps q m = 0 := by
  by_cases hit : ∃ g ∈ maps, p g = m
  · obtain ⟨g, hg, eq⟩ := hit
    right
    unfold distinctCount
    apply Finset.sum_eq_zero
    intro h hh
    exact (falling_full _ _ (right h hh)).2 (fun e => apart g hg h hh (eq.trans e.symm))
  · left
    unfold distinctCount
    apply Finset.sum_eq_zero
    intro g hg
    exact (falling_full _ _ (left g hg)).2 (fun e => hit ⟨g, hg, e⟩)

/-- Absolute difference is taken after summing over maps. -/
def l1 (outcomes : Finset X) (P Q : X → ℕ) : ℕ :=
  ∑ x ∈ outcomes, ((P x : ℤ) - Q x).natAbs

/-- If the signed discrepancy comes entirely from two disjoint remainders
of equal mass, no cancellation is possible between those remainders. -/
theorem l1_disjoint (outcomes : Finset X) (P Q A B : X → ℕ) (C : ℕ)
    (cancel : ∀ x ∈ outcomes, P x + B x = Q x + A x)
    (apart : ∀ x ∈ outcomes, A x = 0 ∨ B x = 0)
    (left : ∑ x ∈ outcomes, A x = C) (right : ∑ x ∈ outcomes, B x = C) :
    l1 outcomes P Q = 2 * C := by
  calc
    _ = ∑ x ∈ outcomes, (A x + B x) := by
      unfold l1
      apply Finset.sum_congr rfl
      intro x hx
      have h := cancel x hx
      rw [show (P x : ℤ) - Q x = (A x : ℤ) - B x by omega]
      rcases apart x hx with ha | hb
      · simp [ha]
      · simp [hb]
    _ = _ := by rw [Finset.sum_add_distrib, left, right, two_mul]

private theorem distinct_total (maps : Finset G) (outcomes : Finset X)
    (p : G → I → ℕ) (m : X → I → ℕ) (N : ℕ)
    (mass : ∀ g ∈ maps, (∑ x ∈ outcomes, falling (p g) (m x)) = N.factorial) :
    (∑ x ∈ outcomes, distinctCount maps p (m x)) = maps.card * N.factorial := by
  unfold distinctCount
  rw [Finset.sum_comm, Finset.sum_congr rfl mass]
  simp

/-- For with-replacement counts `P,Q` of total weight `maps.card * N^N`,
the second equality is the cleared form of total variation `N! / N^N`.
The integer identities themselves require no division or positivity. -/
theorem last_draw (maps : Finset G) (outcomes : Finset X) (N : ℕ)
    (p q : G → I → ℕ) (m : X → I → ℕ) (P Q : X → ℕ)
    (sizeP : ∀ g ∈ maps, ∑ i, p g i = N) (sizeQ : ∀ h ∈ maps, ∑ i, q h i = N)
    (sizeM : ∀ x ∈ outcomes, ∑ i, m x i = N)
    (apart : ∀ g ∈ maps, ∀ h ∈ maps, p g ≠ q h)
    (cancel : ∀ x ∈ outcomes,
      P x + distinctCount maps q (m x) = Q x + distinctCount maps p (m x))
    (massP : ∀ g ∈ maps, (∑ x ∈ outcomes, falling (p g) (m x)) = N.factorial)
    (massQ : ∀ h ∈ maps, (∑ x ∈ outcomes, falling (q h) (m x)) = N.factorial) :
    l1 outcomes P Q = 2 * (maps.card * N.factorial) ∧
      l1 outcomes P Q * N ^ N = 2 * (maps.card * N ^ N) * N.factorial := by
  have eq := l1_disjoint outcomes P Q
    (fun x => distinctCount maps p (m x)) (fun x => distinctCount maps q (m x))
    (maps.card * N.factorial) cancel
    (fun x hx => disjoint_counts maps p q (m x)
      (fun g hg => (sizeP g hg).trans (sizeM x hx).symm)
      (fun h hh => (sizeQ h hh).trans (sizeM x hx).symm) apart)
    (distinct_total maps outcomes p m N massP) (distinct_total maps outcomes q m N massQ)
  refine ⟨eq, ?_⟩
  rw [eq]
  ring

end TetraStereo.Combinatorics.LastDraw

assert_kernel_only TetraStereo.Combinatorics.LastDraw.falling_ne_zero_iff
assert_kernel_only TetraStereo.Combinatorics.LastDraw.falling_full
assert_kernel_only TetraStereo.Combinatorics.LastDraw.disjoint_counts
assert_kernel_only TetraStereo.Combinatorics.LastDraw.l1_disjoint
assert_kernel_only TetraStereo.Combinatorics.LastDraw.last_draw
