import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Antichain
import Mathlib.Order.Preorder.Finite
import TetraStereo.KernelOnly

/-! # A canonical record for positive conjunctions

A query names tests from a finite menu. Its output contains a descriptor if
one realization in the record has that descriptor and passes every named test.
Within each descriptor fibre it suffices to store the inclusion-maximal sets
of tests passed by individual realizations. The record itself may be infinite.
-/

namespace TetraStereo.Combinatorics.PositiveConjunctionProfiles

open Set

variable {X Y I : Type*} [Fintype I]

/-- Tests from the menu that the specified realization passes. -/
noncomputable def passedTests (tests : I → Set X) (x : X) : Finset I := by
  classical
  exact Finset.univ.filter fun i => x ∈ tests i

@[simp] theorem mem_passedTests (tests : I → Set X) (x : X) (i : I) :
    i ∈ passedTests tests x ↔ x ∈ tests i := by
  classical
  simp [passedTests]

/-- All descriptors supported by a single witness passing the conjunction. -/
def positiveReport (q : X → Y) (tests : I → Set X) (A : Set X) (J : Finset I) : Set Y :=
  {y | ∃ x ∈ A, q x = y ∧ ∀ i ∈ J, x ∈ tests i}

/-- Exact profiles of actual realizations with descriptor y. -/
def realizedProfiles (q : X → Y) (tests : I → Set X) (A : Set X) (y : Y) : Set (Finset I) :=
  {P | ∃ x ∈ A, q x = y ∧ passedTests tests x = P}

/-- Inclusion-maximal realized profiles, separately for every descriptor. -/
def maximalProfiles (q : X → Y) (tests : I → Set X) (A : Set X) (y : Y) : Set (Finset I) :=
  {P | Maximal (· ∈ realizedProfiles q tests A y) P}

theorem maximalProfiles_antichain (q : X → Y) (tests : I → Set X) (A : Set X) (y : Y) :
    IsAntichain (· ≤ ·) (maximalProfiles q tests A y) :=
  setOf_maximal_antichain _

private theorem report_iff_profile (q : X → Y) (tests : I → Set X) (A : Set X)
    (y : Y) (J : Finset I) :
    y ∈ positiveReport q tests A J ↔ ∃ P ∈ realizedProfiles q tests A y, J ⊆ P := by
  constructor
  · rintro ⟨x, hx, hq, passed⟩
    exact ⟨_, ⟨x, hx, hq, rfl⟩, fun i hi => (mem_passedTests ..).mpr (passed i hi)⟩
  · rintro ⟨_, ⟨x, hx, hq, rfl⟩, subset⟩
    exact ⟨x, hx, hq, fun i hi => (mem_passedTests ..).mp (subset hi)⟩

/-- Decode every positive query by inclusion in one stored profile. -/
theorem report_iff_maximal_profile (q : X → Y) (tests : I → Set X) (A : Set X)
    (y : Y) (J : Finset I) :
    y ∈ positiveReport q tests A J ↔ ∃ P ∈ maximalProfiles q tests A y, J ⊆ P := by
  rw [report_iff_profile]
  constructor
  · rintro ⟨P, hP, hJ⟩
    obtain ⟨M, hPM, maximal⟩ := (realizedProfiles q tests A y).toFinite.exists_le_maximal hP
    exact ⟨M, maximal, hJ.trans hPM⟩
  · rintro ⟨P, maximal, hJ⟩
    exact ⟨P, maximal.prop, hJ⟩

/-- The answers themselves determine the stored antichain: its entries are
exactly the inclusion-maximal queries returning this descriptor. -/
theorem mem_maximal_profiles_iff (q : X → Y) (tests : I → Set X) (A : Set X)
    (y : Y) (P : Finset I) :
    P ∈ maximalProfiles q tests A y ↔ Maximal (fun J => y ∈ positiveReport q tests A J) P := by
  constructor
  · intro maximal
    refine ⟨(report_iff_profile ..).mpr ⟨P, maximal.prop, fun _ hi => hi⟩, ?_⟩
    intro J feasible hPJ
    obtain ⟨M, hM, hJM⟩ := (report_iff_profile ..).mp feasible
    exact hJM.trans (maximal.2 hM (hPJ.trans hJM))
  · intro maximal
    obtain ⟨M, hM, hPM⟩ := (report_iff_maximal_profile ..).mp maximal.prop
    have feasible := (report_iff_maximal_profile q tests A y M).mpr ⟨M, hM, fun _ hi => hi⟩
    exact maximal.eq_of_ge feasible hPM ▸ hM

/-- Two records return the same descriptor sets on every positive conjunction
exactly when their per-descriptor maximal realized profiles agree. -/
theorem positive_reports_eq_iff_maximal_profiles_eq (q : X → Y) (tests : I → Set X)
    (A B : Set X) :
    (∀ J, positiveReport q tests A J = positiveReport q tests B J) ↔
      maximalProfiles q tests A = maximalProfiles q tests B := by
  constructor
  · intro equal
    funext y
    ext P
    simp only [mem_maximal_profiles_iff, equal]
  · intro equal J
    ext y
    simp only [report_iff_maximal_profile, equal]

omit [Fintype I] in
/-- The empty conjunction returns all realized descriptors, including those
whose only profile is the empty set. -/
theorem empty_query_report (q : X → Y) (tests : I → Set X) (A : Set X) :
    positiveReport q tests A ∅ = q '' A := by
  ext y
  simp [positiveReport]

/-- An empty fibre stores no profiles. -/
theorem maximal_profiles_empty_fibre (q : X → Y) (tests : I → Set X) (A : Set X)
    (y : Y) (absent : y ∉ q '' A) : maximalProfiles q tests A y = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro P maximal
  obtain ⟨x, hx, hq, _⟩ := maximal.prop
  exact absent ⟨x, hx, hq⟩

assert_kernel_only TetraStereo.Combinatorics.PositiveConjunctionProfiles.maximalProfiles_antichain
assert_kernel_only TetraStereo.Combinatorics.PositiveConjunctionProfiles.report_iff_maximal_profile
assert_kernel_only TetraStereo.Combinatorics.PositiveConjunctionProfiles.mem_maximal_profiles_iff
assert_kernel_only TetraStereo.Combinatorics.PositiveConjunctionProfiles.positive_reports_eq_iff_maximal_profiles_eq
assert_kernel_only TetraStereo.Combinatorics.PositiveConjunctionProfiles.empty_query_report
assert_kernel_only TetraStereo.Combinatorics.PositiveConjunctionProfiles.maximal_profiles_empty_fibre

end TetraStereo.Combinatorics.PositiveConjunctionProfiles
