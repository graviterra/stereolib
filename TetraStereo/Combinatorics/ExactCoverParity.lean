import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import TetraStereo.KernelOnly

/-! # Exact cover as odd coverage with a bound on total incidence

A selection is a finite set of indices. Distinct indices may name identical
sets, and the empty universe and empty sets are allowed. Incidences outside
the universe are charged as well, so the reverse implication does not have
to assume in advance that every selected set lies inside the universe.
-/

namespace TetraStereo.Combinatorics.ExactCoverParity

variable {X I : Type*}

/-- For positive multiplicities the least possible sum is attained exactly
when every item has multiplicity one. -/
theorem sum_eq_card_iff (U : Finset X) (c : X → ℕ) (covered : ∀ u ∈ U, 1 ≤ c u) :
    (∑ u ∈ U, c u) = U.card ↔ ∀ u ∈ U, c u = 1 := by
  have ones : (∑ _u ∈ U, (1 : ℕ)) = U.card := by simp
  constructor
  · intro eq u hu
    by_contra ne
    have strict : (∑ _u ∈ U, (1 : ℕ)) < ∑ v ∈ U, c v :=
      Finset.sum_lt_sum covered ⟨u, hu, lt_of_le_of_ne (covered u hu) (Ne.symm ne)⟩
    rw [ones, eq] at strict
    exact (lt_irrefl _ strict)
  · intro once
    exact (Finset.sum_congr rfl once).trans ones

/-- With odd multiplicities the excess consists of whole pairs of
incidences at each item. -/
theorem odd_excess (U : Finset X) (c : X → ℕ) (odd : ∀ u ∈ U, c u % 2 = 1) :
    (∑ u ∈ U, c u) = U.card + 2 * ∑ u ∈ U, c u / 2 := by
  calc
    _ = ∑ u ∈ U, (1 + 2 * (c u / 2)) := by
      apply Finset.sum_congr rfl
      intro u hu
      have := odd u hu
      omega
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp

variable [DecidableEq X]

/-- Number of selected indices whose sets contain the item. -/
def occurrences (sets : I → Finset X) (chosen : Finset I) (u : X) : ℕ :=
  (chosen.filter fun i => u ∈ sets i).card

/-- The total number of selected incidences, including any outside the universe. -/
def cost (sets : I → Finset X) (chosen : Finset I) : ℕ :=
  ∑ i ∈ chosen, (sets i).card

/-- Exact coverage refers to the chosen indices, not just the distinct
values of the corresponding sets. -/
def ExactCover (U : Finset X) (sets : I → Finset X) (chosen : Finset I) : Prop :=
  (∀ i ∈ chosen, sets i ⊆ U) ∧ ∀ u ∈ U, ∃! i, i ∈ chosen ∧ u ∈ sets i

/-- Parity imposes one equation per item in the universe. -/
def OddCover (U : Finset X) (sets : I → Finset X) (chosen : Finset I) : Prop :=
  ∀ u ∈ U, occurrences sets chosen u % 2 = 1

theorem occurrences_eq_one_iff (sets : I → Finset X) (chosen : Finset I) (u : X) :
    occurrences sets chosen u = 1 ↔ ∃! i, i ∈ chosen ∧ u ∈ sets i := by
  classical
  rw [occurrences, Finset.card_eq_one]
  constructor
  · rintro ⟨i, eq⟩
    have hit : i ∈ chosen.filter (fun k => u ∈ sets k) := by
      rw [eq]
      exact Finset.mem_singleton_self _
    refine ⟨i, Finset.mem_filter.mp hit, ?_⟩
    intro j hj
    have mem : j ∈ chosen.filter (fun k => u ∈ sets k) := Finset.mem_filter.mpr hj
    rw [eq] at mem
    exact Finset.mem_singleton.mp mem
  · rintro ⟨i, hi, unique⟩
    refine ⟨i, ?_⟩
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨unique j, fun h => h.symm ▸ hi⟩

/-- Double-count incidences by swapping the item and set sums. -/
theorem cost_decomposition (U : Finset X) (sets : I → Finset X) (chosen : Finset I) :
    cost sets chosen = (∑ u ∈ U, occurrences sets chosen u) +
      ∑ i ∈ chosen, (sets i \ U).card := by
  have inside : (∑ u ∈ U, occurrences sets chosen u) =
      ∑ i ∈ chosen, (sets i ∩ U).card := by
    simp only [occurrences, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
  rw [inside, ← Finset.sum_add_distrib]
  unfold cost
  apply Finset.sum_congr rfl
  intro i _
  exact (Finset.card_inter_add_card_sdiff (sets i) U).symm

theorem cost_eq_sum (U : Finset X) (sets : I → Finset X) (chosen : Finset I)
    (inside : ∀ i ∈ chosen, sets i ⊆ U) :
    cost sets chosen = ∑ u ∈ U, occurrences sets chosen u := by
  rw [cost_decomposition U]
  have zero : (∑ i ∈ chosen, (sets i \ U).card) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (inside i hi), Finset.card_empty]
  rw [zero, add_zero]

/-- The parity equations plus a single upper bound characterize an exact
cover. This applies even if there are extraneous items in candidate sets. -/
theorem exactCover_iff (U : Finset X) (sets : I → Finset X) (chosen : Finset I) :
    ExactCover U sets chosen ↔ OddCover U sets chosen ∧ cost sets chosen ≤ U.card := by
  constructor
  · rintro ⟨inside, unique⟩
    have once : ∀ u ∈ U, occurrences sets chosen u = 1 :=
      fun u hu => (occurrences_eq_one_iff sets chosen u).mpr (unique u hu)
    constructor
    · intro u hu
      rw [once u hu]
    · rw [cost_eq_sum U sets chosen inside, (Finset.sum_congr rfl once)]
      simp
  · rintro ⟨odd, bound⟩
    have covered : ∀ u ∈ U, 1 ≤ occurrences sets chosen u := by
      intro u hu
      have := odd u hu
      omega
    have lower : U.card ≤ ∑ u ∈ U, occurrences sets chosen u := by
      simpa using (Finset.sum_le_sum covered)
    rw [cost_decomposition U] at bound
    have zero : (∑ i ∈ chosen, (sets i \ U).card) = 0 := by omega
    have exactSum : (∑ u ∈ U, occurrences sets chosen u) = U.card := by omega
    constructor
    · intro i hi
      apply Finset.sdiff_eq_empty_iff_subset.mp
      apply Finset.card_eq_zero.mp
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero i hi
    · intro u hu
      apply (occurrences_eq_one_iff sets chosen u).mp
      exact (sum_eq_card_iff U _ covered).mp exactSum u hu

/-- Odd coverage already spends at least one incidence per item. -/
theorem oddCover_cost_lower (U : Finset X) (sets : I → Finset X) (chosen : Finset I)
    (odd : OddCover U sets chosen) : U.card ≤ cost sets chosen := by
  rw [cost_decomposition U, odd_excess U _ odd]
  omega

instance decidableOddCover (U : Finset X) (sets : I → Finset X) (chosen : Finset I) :
    Decidable (OddCover U sets chosen) := by
  unfold OddCover
  infer_instance

/-- Decide uniqueness by counting indices in the selected finite set.
The ambient index type need not be finite. -/
instance decidableExactCover (U : Finset X) (sets : I → Finset X) (chosen : Finset I) :
    Decidable (ExactCover U sets chosen) := by
  refine decidable_of_iff ((∀ i ∈ chosen, sets i ⊆ U) ∧
    ∀ u ∈ U, occurrences sets chosen u = 1) ?_
  simp only [ExactCover, occurrences_eq_one_iff]

/-- The identity on selections is a bijection. In particular it preserves
the distinction between different indices carrying identical sets. -/
theorem exactCover_filter (U : Finset X) (sets : I → Finset X) (pool : Finset I) :
    pool.powerset.filter (ExactCover U sets) =
      pool.powerset.filter (fun s => OddCover U sets s ∧ cost sets s = U.card) := by
  ext s
  rw [Finset.mem_filter, Finset.mem_filter, exactCover_iff]
  constructor
  · rintro ⟨mem, odd, le⟩
    exact ⟨mem, odd, le.antisymm (oddCover_cost_lower U sets s odd)⟩
  · rintro ⟨mem, odd, eq⟩
    exact ⟨mem, odd, eq.le⟩

theorem exactCover_count (U : Finset X) (sets : I → Finset X) (pool : Finset I) :
    (pool.powerset.filter (ExactCover U sets)).card =
      (pool.powerset.filter (fun s => OddCover U sets s ∧ cost sets s = U.card)).card :=
  congrArg Finset.card (exactCover_filter U sets pool)

/-- On a universe of size `3q`, an odd cover by triples uses at least `q`
indices, and those with at most `q` indices are exactly the exact covers. -/
theorem triple_cover_bound (U : Finset X) (sets : I → Finset X) (chosen : Finset I)
    (q : ℕ) (size : U.card = 3 * q) (triples : ∀ i ∈ chosen, (sets i).card = 3) :
    (OddCover U sets chosen → q ≤ chosen.card) ∧
    (ExactCover U sets chosen ↔ OddCover U sets chosen ∧ chosen.card ≤ q) := by
  have total : cost sets chosen = 3 * chosen.card := by
    unfold cost
    rw [Finset.sum_congr rfl triples]
    simp [Nat.mul_comm]
  constructor
  · intro odd
    have lower := oddCover_cost_lower U sets chosen odd
    omega
  · rw [exactCover_iff, total, size, show 3 * chosen.card ≤ 3 * q ↔ chosen.card ≤ q by omega]

section Pivot

variable [DecidableEq I] {U : Finset X} {sets : I → Finset X} {s : Finset I} {i : I}

private theorem erase_row (h : ExactCover U sets s) (hi : i ∈ s) :
    ExactCover (U \ sets i) sets (s.erase i) := by
  constructor
  · intro j hj v hv
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hj
    have inU := h.1 j mem hv
    exact Finset.mem_sdiff.mpr ⟨inU, fun hit =>
      ne ((h.2 v inU).unique ⟨mem, hv⟩ ⟨hi, hit⟩)⟩
  · intro v hv
    obtain ⟨inU, miss⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨j, ⟨mem, hit⟩, unique⟩ := h.2 v inU
    have ne : j ≠ i := fun eq => miss (eq ▸ hit)
    refine ⟨j, ⟨Finset.mem_erase.mpr ⟨ne, mem⟩, hit⟩, ?_⟩
    rintro k ⟨hk, vk⟩
    exact unique k ⟨(Finset.mem_erase.mp hk).2, vk⟩

private theorem restore_row (h : ExactCover (U \ sets i) sets s) (inside : sets i ⊆ U) :
    ExactCover U sets (insert i s) := by
  constructor
  · intro j hj v hv
    rcases Finset.mem_insert.mp hj with rfl | mem
    · exact inside hv
    · exact (Finset.mem_sdiff.mp (h.1 j mem hv)).1
  · intro v hv
    by_cases hit : v ∈ sets i
    · refine ⟨i, ⟨Finset.mem_insert_self _ _, hit⟩, ?_⟩
      rintro j ⟨hj, vj⟩
      rcases Finset.mem_insert.mp hj with eq | mem
      · exact eq
      · exact ((Finset.mem_sdiff.mp (h.1 j mem vj)).2 hit).elim
    · obtain ⟨j, ⟨mem, vj⟩, unique⟩ := h.2 v (Finset.mem_sdiff.mpr ⟨hv, hit⟩)
      refine ⟨j, ⟨Finset.mem_insert_of_mem mem, vj⟩, ?_⟩
      rintro k ⟨hk, vk⟩
      rcases Finset.mem_insert.mp hk with eq | old
      · exact (hit (eq ▸ vk)).elim
      · exact unique k ⟨old, vk⟩

/-- Deleting a fixed nonempty row bijects covers containing that row with
covers of its complement. Keeping the same pool is valid because every
selected row must be contained in the remaining universe. -/
theorem pivot_row_count (pool : Finset I) (hi : i ∈ pool)
    (inside : sets i ⊆ U) (nonempty : (sets i).Nonempty) :
    ((pool.powerset.filter (ExactCover U sets)).filter (fun s => i ∈ s)).card =
      (pool.powerset.filter (ExactCover (U \ sets i) sets)).card := by
  refine Finset.card_bij' (fun s _ => s.erase i) (fun t _ => insert i t) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨cover, mem⟩ := Finset.mem_filter.mp hs
    obtain ⟨sub, exactS⟩ := Finset.mem_filter.mp cover
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset i s).trans (Finset.mem_powerset.mp sub)), erase_row exactS mem⟩
  · intro t ht
    obtain ⟨sub, exactT⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self _ _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hi (Finset.mem_powerset.mp sub)), restore_row exactT inside⟩
  · intro s hs
    exact Finset.insert_erase (Finset.mem_filter.mp hs).2
  · intro t ht
    apply Finset.erase_insert
    intro mem
    obtain ⟨v, hv⟩ := nonempty
    have insideT := (Finset.mem_filter.mp ht).2
    exact (Finset.mem_sdiff.mp (insideT.1 i mem hv)).2 hv

/-- Algorithm X may branch on any item in the universe. Every exact cover
contributes to exactly one summand, even with repeated rows or empty rows. -/
theorem algorithmX_step (U : Finset X) (sets : I → Finset X) (pool : Finset I)
    {u : X} (hu : u ∈ U) :
    (pool.powerset.filter (ExactCover U sets)).card =
      ∑ i ∈ pool.filter (fun i => u ∈ sets i ∧ sets i ⊆ U),
        (pool.powerset.filter (ExactCover (U \ sets i) sets)).card := by
  let covers := pool.powerset.filter (ExactCover U sets)
  let rows := pool.filter (fun i => u ∈ sets i ∧ sets i ⊆ U)
  have once : ∀ s ∈ covers, (∑ i ∈ rows, if i ∈ s then (1 : ℕ) else 0) = 1 := by
    intro s hs
    obtain ⟨sub, h⟩ := Finset.mem_filter.mp hs
    have same : rows.filter (fun i => i ∈ s) = s.filter (fun i => u ∈ sets i) := by
      ext i
      simp only [rows, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, hit, _⟩, mem⟩
        exact ⟨mem, hit⟩
      · rintro ⟨mem, hit⟩
        exact ⟨⟨Finset.mem_powerset.mp sub mem, hit, h.1 i mem⟩, mem⟩
    rw [← Finset.card_filter, same]
    exact (occurrences_eq_one_iff sets s u).mpr (h.2 u hu)
  calc
    _ = ∑ s ∈ covers, ∑ i ∈ rows, if i ∈ s then (1 : ℕ) else 0 := by
      rw [Finset.sum_congr rfl once]
      simp [covers]
    _ = ∑ i ∈ rows, ∑ s ∈ covers, if i ∈ s then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨mem, hit, inside⟩ := Finset.mem_filter.mp hi
      rw [← Finset.card_filter]
      exact pivot_row_count pool mem inside ⟨u, hit⟩

end Pivot

end TetraStereo.Combinatorics.ExactCoverParity

assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.sum_eq_card_iff
assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.odd_excess
assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.occurrences_eq_one_iff
assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.cost_decomposition
assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.cost_eq_sum
assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.exactCover_iff
assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.oddCover_cost_lower
assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.exactCover_filter
assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.exactCover_count
assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.triple_cover_bound
assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.pivot_row_count
assert_kernel_only TetraStereo.Combinatorics.ExactCoverParity.algorithmX_step
