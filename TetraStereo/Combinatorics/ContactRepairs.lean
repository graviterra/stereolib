import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import TetraStereo.KernelOnly

/-! # Nearest repairs after puncturing a binary code

Binary words are represented by their supports. A full distance bound and
the sphere equality one coordinate down make each puncturing perfect.
For a word outside all radius-t balls, every position belongs to exactly
one correction of size t+1. No linearity or parity hypothesis is needed.
-/

namespace TetraStereo.Combinatorics.ContactRepairs

open Finset
open scoped symmDiff

def volume (n t : ℕ) := ∑ k ∈ range (t + 1), n.choose k

variable {I : Type*} [DecidableEq I] {C : Finset (Finset I)} {t : ℕ}

def Separated (C : Finset (Finset I)) (t : ℕ) : Prop :=
  ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 * t + 2 ≤ (c ∆ d).card

def repairs (C : Finset (Finset I)) (t : ℕ) (y : Finset I) :=
  C.filter fun c => (c ∆ y).card = t + 1

private def errors (s : Finset I) (t : ℕ) :=
  (range (t + 1)).biUnion fun k => s.powersetCard k

private theorem mem_errors {s e : Finset I} :
    e ∈ errors s t ↔ e ⊆ s ∧ e.card ≤ t := by
  simp only [errors, mem_biUnion, mem_range, mem_powersetCard]
  constructor
  · rintro ⟨k,hk,sub,rfl⟩
    exact ⟨sub, by omega⟩
  · rintro ⟨sub,h⟩
    exact ⟨_, by omega, sub, rfl⟩

private theorem card_errors (s : Finset I) (t : ℕ) :
    (errors s t).card = volume s.card t := by
  have dis : (↑(range (t + 1)) : Set ℕ).PairwiseDisjoint (fun k => s.powersetCard k) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun e hi hj =>
      ne ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  simp only [errors, card_biUnion dis, card_powersetCard, volume]

private theorem erase_delta (c y : Finset I) (i : I) :
    (c ∆ y).erase i = c.erase i ∆ y.erase i := by
  ext j
  by_cases h : j = i <;> simp [mem_symmDiff, h]

private theorem puncture_unique (sep : Separated C t) (i : I) (y : Finset I)
    {c d : Finset I} (hc : c ∈ C) (hd : d ∈ C)
    (h : ((c ∆ y).erase i).card ≤ t) (k : ((d ∆ y).erase i).card ≤ t) :
    c = d := by
  by_contra ne
  have far := sep c hc d hd ne
  have tri : c ∆ d ⊆ (c ∆ y) ∪ (d ∆ y) := by
    rw [symmDiff_comm d y]
    exact symmDiff_triangle c y d
  have sub : c ∆ d ⊆ insert i ((c ∆ y).erase i ∪ (d ∆ y).erase i) := by
    intro j hj
    by_cases eq : j = i
    · exact mem_insert.mpr (.inl eq)
    · simpa [eq] using tri hj
  have bound := (card_le_card sub).trans (card_insert_le _ _)
  have := card_union_le ((c ∆ y).erase i) ((d ∆ y).erase i)
  omega

variable [Fintype I]

def SphereEquality (C : Finset (Finset I)) (t : ℕ) : Prop :=
  C.card * volume (Fintype.card I - 1) t = 2 ^ (Fintype.card I - 1)

private def ball (i : I) (t : ℕ) (c : Finset I) :=
  (errors (univ.erase i) t).image fun e => c.erase i ∆ e

private theorem inside (i : I) (t : ℕ) (c : Finset I) :
    ball i t c ⊆ (univ.erase i).powerset := by
  intro y hy
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  apply mem_powerset.mpr
  intro j hj
  rcases mem_symmDiff.mp hj with h | h
  · exact mem_erase.mpr ⟨(mem_erase.mp h.1).1, mem_univ _⟩
  · exact (mem_errors.mp he).1 h.1

private theorem mem_ball (i : I) (t : ℕ) (c y : Finset I) :
    y.erase i ∈ ball i t c ↔ ((c ∆ y).erase i).card ≤ t := by
  constructor
  · intro hy
    obtain ⟨e,he,eq⟩ := mem_image.mp hy
    rw [erase_delta, ← eq, symmDiff_symmDiff_cancel_left]
    exact (mem_errors.mp he).2
  · intro h
    refine mem_image.mpr ⟨(c ∆ y).erase i, mem_errors.mpr ⟨?_, h⟩, ?_⟩
    · intro j hj
      exact mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ _⟩
    · rw [erase_delta, symmDiff_symmDiff_cancel_left]

private theorem ball_size (i : I) (t : ℕ) (c : Finset I) :
    (ball i t c).card = volume (Fintype.card I - 1) t := by
  rw [ball, card_image_of_injective _ (symmDiff_right_injective (c.erase i)),
    card_errors, card_erase_of_mem (mem_univ _), card_univ]

/-- Every puncturing decodes every word uniquely at radius t. -/
theorem puncture (sep : Separated C t) (tight : SphereEquality C t)
    (i : I) (y : Finset I) : ∃! c, c ∈ C ∧ ((c ∆ y).erase i).card ≤ t := by
  have dis : (C : Set (Finset I)).PairwiseDisjoint (ball i t) := by
    intro c hc d hd ne
    apply disjoint_left.mpr
    intro z hz hw
    have hz' : z.erase i = z := erase_eq_of_notMem fun hi =>
      (mem_erase.mp (mem_powerset.mp (inside i t c hz) hi)).1 rfl
    exact ne (puncture_unique sep i z hc hd
      ((mem_ball _ _ _ _).mp (hz'.symm ▸ hz)) ((mem_ball _ _ _ _).mp (hz'.symm ▸ hw)))
  have full : C.biUnion (ball i t) = (univ.erase i).powerset := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp hz
      exact inside _ _ _ hc
    · rw [card_powerset, card_erase_of_mem (mem_univ _), card_univ, card_biUnion dis]
      simp only [ball_size, sum_const]
      exact le_of_eq tight.symm
  have hy : y.erase i ∈ C.biUnion (ball i t) := by
    rw [full, mem_powerset]
    exact fun j hj => mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ _⟩
  obtain ⟨c,hc,h⟩ := mem_biUnion.mp hy
  have near := (mem_ball i t c y).mp h
  exact ⟨c, ⟨hc,near⟩, fun d hd => puncture_unique sep i y hd.1 hc hd.2 near⟩

omit [Fintype I] in
private theorem repair_iff {y : Finset I} (outside : ∀ c ∈ C, t < (c ∆ y).card)
    (i : I) (c : Finset I) :
    c ∈ repairs C t y ∧ i ∈ c ∆ y ↔ c ∈ C ∧ ((c ∆ y).erase i).card ≤ t := by
  rw [repairs, mem_filter]
  constructor
  · rintro ⟨⟨hc,h⟩,hi⟩
    have := card_erase_add_one hi
    exact ⟨hc, by omega⟩
  · rintro ⟨hc,h⟩
    have far := outside c hc
    have hi : i ∈ c ∆ y := by
      by_contra hn
      rw [erase_eq_of_notMem hn] at h
      omega
    have := card_erase_add_one hi
    exact ⟨⟨hc,by omega⟩, hi⟩

/-- Every position belongs to exactly one nearest correction support. -/
theorem unique_repair (sep : Separated C t) (tight : SphereEquality C t)
    {y : Finset I} (outside : ∀ c ∈ C, t < (c ∆ y).card) (i : I) :
    ∃! c, c ∈ repairs C t y ∧ i ∈ c ∆ y := by
  simp only [repair_iff outside]
  exact puncture sep tight i y

/-- The nearest correction supports form a partition into blocks of size t+1. -/
theorem partition (sep : Separated C t) (tight : SphereEquality C t)
    {y : Finset I} (outside : ∀ c ∈ C, t < (c ∆ y).card) :
    (repairs C t y : Set (Finset I)).PairwiseDisjoint (fun c => c ∆ y) ∧
    (repairs C t y).biUnion (fun c => c ∆ y) = univ ∧
    (repairs C t y).card * (t + 1) = Fintype.card I := by
  have dis : (repairs C t y : Set (Finset I)).PairwiseDisjoint (fun c => c ∆ y) := by
    intro c hc d hd ne
    exact disjoint_left.mpr fun i hi hj =>
      ne ((unique_repair sep tight outside i).unique ⟨hc,hi⟩ ⟨hd,hj⟩)
  have full : (repairs C t y).biUnion (fun c => c ∆ y) = univ :=
    eq_univ_of_forall fun i => mem_biUnion.mpr (unique_repair sep tight outside i).exists
  refine ⟨dis, full, ?_⟩
  calc
    _ = ∑ _c ∈ repairs C t y, (t + 1) := by simp
    _ = ∑ c ∈ repairs C t y, (c ∆ y).card := sum_congr rfl fun c h => (mem_filter.mp h).2.symm
    _ = _ := by rw [← card_biUnion dis, full, card_univ]

theorem count (sep : Separated C t) (tight : SphereEquality C t)
    {y : Finset I} (outside : ∀ c ∈ C, t < (c ∆ y).card) :
    (repairs C t y).card = Fintype.card I / (t + 1) := by
  rw [← (partition sep tight outside).2.2, Nat.mul_div_cancel _ (Nat.succ_pos _)]

/-- At the extended Golay parameters the partition consists of six tetrads. -/
theorem sextet (length : Fintype.card I = 24) (size : C.card = 4096)
    (sep : Separated C 3) {y : Finset I} (outside : ∀ c ∈ C, 3 < (c ∆ y).card) :
    (repairs C 3 y).card = 6 ∧ ∀ i, ∃! c, c ∈ repairs C 3 y ∧ i ∈ c ∆ y := by
  have tight : SphereEquality C 3 := by
    rw [SphereEquality, size, length, volume]
    decide
  exact ⟨by rw [count sep tight outside, length], unique_repair sep tight outside⟩

assert_kernel_only TetraStereo.Combinatorics.ContactRepairs.puncture
assert_kernel_only TetraStereo.Combinatorics.ContactRepairs.unique_repair
assert_kernel_only TetraStereo.Combinatorics.ContactRepairs.partition
assert_kernel_only TetraStereo.Combinatorics.ContactRepairs.count
assert_kernel_only TetraStereo.Combinatorics.ContactRepairs.sextet

end TetraStereo.Combinatorics.ContactRepairs
