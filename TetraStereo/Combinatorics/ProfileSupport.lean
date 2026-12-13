import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin
import TetraStereo.KernelOnly

/-! # Mass of an integer profile and size of an incidence support

Levels are ordered by increasing mass. Their multiplicities need not be
ordered. All sums below are finite, even when the ambient types are not.
The final incidence bound requires no order on rows or positions.
-/

namespace TetraStereo.Combinatorics.ProfileSupport

section Levels

variable {L : Type*} [LinearOrder L]

/-- The zero-based index among the active levels. -/
def rank (levels : Finset L) (j : L) : ℕ := (levels.filter (· < j)).card

/-- Earlier levels inject into the natural numbers below the current mass. -/
theorem rank_le_mass (levels : Finset L) (c : L → ℕ)
    (inc : StrictMonoOn c (levels : Set L)) {j : L} (hj : j ∈ levels) :
    rank levels j ≤ c j := by
  have h : (levels.filter (· < j)).card ≤ (Finset.range (c j)).card := by
    apply Finset.card_le_card_of_injOn c
    · intro i hi
      obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_range.mpr (inc mem hj lt)
    · intro i hi k hk eq
      exact inc.injOn (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hk).1 eq
  simpa only [rank, Finset.card_range] using h

/-- With positive multiplicities equality requires consecutive integer
masses starting at zero, with no missing level. -/
theorem mass_bound (levels : Finset L) (c n : L → ℕ)
    (inc : StrictMonoOn c (levels : Set L)) (pos : ∀ j ∈ levels, 0 < n j) :
    (∑ j ∈ levels, rank levels j * n j) ≤ (∑ j ∈ levels, c j * n j) ∧
    ((∑ j ∈ levels, rank levels j * n j) = (∑ j ∈ levels, c j * n j) ↔
      ∀ j ∈ levels, c j = rank levels j) := by
  have each : ∀ j ∈ levels, rank levels j * n j ≤ c j * n j :=
    fun j hj => Nat.mul_le_mul_right _ (rank_le_mass levels c inc hj)
  refine ⟨Finset.sum_le_sum each, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le each]
  constructor
  · exact fun h j hj => Nat.eq_of_mul_eq_mul_right (pos j hj) (h j hj).symm
  · intro h j hj
    rw [h j hj]

/-- Charge each unordered pair its smaller multiplicity. Charging instead
the multiplicity of the later level gives the rank sum. This is tight
precisely when the multiplicities are nonincreasing in the given order. -/
theorem pair_min_bound (levels : Finset L) (n : L → ℕ) :
    (∑ j ∈ levels, ∑ i ∈ levels.filter (· < j), min (n i) (n j)) ≤
      (∑ j ∈ levels, rank levels j * n j) ∧
    ((∑ j ∈ levels, ∑ i ∈ levels.filter (· < j), min (n i) (n j)) =
      (∑ j ∈ levels, rank levels j * n j) ↔ AntitoneOn n (levels : Set L)) := by
  have each (j : L) : ∀ i ∈ levels.filter (· < j), min (n i) (n j) ≤ n j :=
    fun _ _ => min_le_right _ _
  have total (j : L) : rank levels j * n j =
      ∑ _i ∈ levels.filter (· < j), n j := by simp [rank]
  have row : ∀ j ∈ levels, (∑ i ∈ levels.filter (· < j), min (n i) (n j)) ≤
      rank levels j * n j := by
    intro j _
    rw [total]
    exact Finset.sum_le_sum (each j)
  refine ⟨Finset.sum_le_sum row, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le row]
  constructor
  · intro h i hi j hj le
    rcases le.eq_or_lt with eq | lt
    · exact le_of_eq (congrArg n eq.symm)
    have equal := h j hj
    rw [total, Finset.sum_eq_sum_iff_of_le (each j)] at equal
    exact min_eq_right_iff.mp (equal i (Finset.mem_filter.mpr ⟨hi, lt⟩))
  · intro anti j hj
    rw [total]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hi
    exact min_eq_right (anti mem hj lt.le)

/-- The rank bound in the usual notation for a list of `s` active levels. -/
theorem indexed_mass_bound {s : ℕ} (c n : Fin s → ℕ) (inc : StrictMono c)
    (pos : ∀ j, 0 < n j) :
    (∑ j : Fin s, j.val * n j) ≤ (∑ j, c j * n j) ∧
    ((∑ j : Fin s, j.val * n j) = (∑ j, c j * n j) ↔ ∀ j, c j = j.val) := by
  have index (j : Fin s) : rank Finset.univ j = j.val := by
    have below : Finset.univ.filter (· < j) = Finset.Iio j := by ext; simp
    rw [rank, below, Fin.card_Iio]
  simpa only [index, Finset.mem_univ, forall_const] using
    mass_bound Finset.univ c n (fun _ _ _ _ lt => inc lt) (fun j _ => pos j)

end Levels

/-- Every support row meets exactly `m` positions, and every position meets
at least `p` rows. If there are at least `s*m` positions and `m` is positive,
double-counting incidences forces at least `s*p` support rows. -/
theorem incidence_bound {A I : Type*} (rows : Finset A) (positions : Finset I)
    (X : A → I → Prop) [∀ a i, Decidable (X a i)] (m p s : ℕ)
    (width : ∀ a ∈ rows, (positions.filter (X a)).card = m)
    (height : ∀ i ∈ positions, p ≤ (rows.filter (fun a => X a i)).card)
    (many : s * m ≤ positions.card) (positive : 0 < m) :
    s * p ≤ rows.card := by
  refine Nat.le_of_mul_le_mul_right ?_ positive
  calc
    s * p * m = s * m * p := Nat.mul_right_comm _ _ _
    _ ≤ positions.card * p := Nat.mul_le_mul_right _ many
    _ = ∑ _i ∈ positions, p := by simp
    _ ≤ ∑ i ∈ positions, (rows.filter (fun a => X a i)).card := Finset.sum_le_sum height
    _ = ∑ a ∈ rows, (positions.filter (X a)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ = ∑ _a ∈ rows, m := Finset.sum_congr rfl width
    _ = rows.card * m := by simp

end TetraStereo.Combinatorics.ProfileSupport

assert_kernel_only TetraStereo.Combinatorics.ProfileSupport.rank_le_mass
assert_kernel_only TetraStereo.Combinatorics.ProfileSupport.mass_bound
assert_kernel_only TetraStereo.Combinatorics.ProfileSupport.pair_min_bound
assert_kernel_only TetraStereo.Combinatorics.ProfileSupport.indexed_mass_bound
assert_kernel_only TetraStereo.Combinatorics.ProfileSupport.incidence_bound
