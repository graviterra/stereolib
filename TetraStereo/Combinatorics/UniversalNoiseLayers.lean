import TetraStereo.KernelOnly
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Nontrivial.Defs
import Mathlib.Data.Nat.Find

/-!
# Hamming layers of separated blocks

The minimum number of flips to a block singles out at most one block
within the error budget. Along a shortest path to another block every
intermediate distance occurs, regardless of either block's internal shape.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Layers

-- The namespace groups all theorems about the Layers interface.
set_option linter.dupNamespace false in
structure Layers (S X : Type) (t : ℕ) where
  cost : S → X → ℕ
  unique : ∀ {s r x}, cost s x ≤ t → cost r x ≤ t → s = r
  hit : ∀ (s : S) (i : Fin (t+1)), ∃ x, cost s x = i.val

open scoped symmDiff

variable {S ι : Type} [DecidableEq ι]

private theorem triangle (x y z : Finset ι) :
    (x ∆ z).card ≤ (x ∆ y).card + (y ∆ z).card := by
  have sub : x ∆ z ⊆ (x ∆ y) ∪ (y ∆ z) := by
    simpa only [symmDiff_assoc,symmDiff_symmDiff_cancel_left] using
      (Finset.symmDiff_subset_union (s := x ∆ y) (t := y ∆ z))
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

section Distance
variable (B : Set (Finset ι)) (ne : B.Nonempty)
include ne

private theorem attained (x : Finset ι) :
    ∃ n : ℕ, ∃ y ∈ B, (x ∆ y).card = n := by
  obtain ⟨y,hy⟩ := ne
  exact ⟨_,y,hy,rfl⟩

open scoped Classical in
noncomputable def distance (x : Finset ι) := Nat.find (attained B ne x)

theorem nearest (x : Finset ι) : ∃ y ∈ B, (x ∆ y).card = distance B ne x := by
  classical
  exact Nat.find_spec (attained B ne x)

theorem distance_le (x : Finset ι) (n : ℕ) :
    distance B ne x ≤ n ↔ ∃ y ∈ B, (x ∆ y).card ≤ n := by
  classical
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := nearest B ne x
    exact ⟨y,hy,eq.trans_le h⟩
  rintro ⟨y,hy,le⟩
  exact (Nat.find_min' (attained B ne x) ⟨y,hy,rfl⟩).trans le

/-- Every integer up to the distance of a given pattern is attained.
Take a shortest path from a nearest block element to that pattern.
A closer block element at any intermediate step would shorten the path. -/
theorem shell (x : Finset ι) (n : ℕ) (hn : n ≤ distance B ne x) :
    ∃ z, distance B ne z = n := by
  obtain ⟨y,hy,eq⟩ := nearest B ne x
  obtain ⟨F,sub,count⟩ := Finset.exists_subset_card_eq (hn.trans_eq eq.symm)
  let z := y ∆ F
  have first : (z ∆ y).card = n := by
    rw [show z = y ∆ F from rfl,symmDiff_symmDiff_self',count]
  have last : (x ∆ z).card = distance B ne x - n := by
    rw [show z = y ∆ F from rfl,← symmDiff_assoc,symmDiff_of_ge sub,
        Finset.card_sdiff_of_subset sub,eq,count]
  refine ⟨z,le_antisymm ((distance_le B ne z n).mpr ⟨y,hy,first.le⟩) ?_⟩
  obtain ⟨w,hw,dw⟩ := nearest B ne z
  have bound := (distance_le B ne x _).mpr ⟨w,hw,triangle x z w⟩
  rw [last,dw] at bound
  omega
end Distance

variable [Nontrivial S] (t : ℕ) (A : S → Set (Finset ι)) (ne : ∀ s, (A s).Nonempty)
    (sep : ∀ ⦃s r⦄, s ≠ r → ∀ x ∈ A s, ∀ y ∈ A r, 2*t < (x ∆ y).card)

/-- This also works on an infinite index type with finitely supported signs. -/
noncomputable def ofHamming : Layers S (Finset ι) t where
  cost s x := distance (A s) (ne s) x
  unique := by
    intro s r x hs hr
    by_contra h
    obtain ⟨y,hy,dy⟩ := (distance_le (A s) (ne s) x t).mp hs
    obtain ⟨z,hz,dz⟩ := (distance_le (A r) (ne r) x t).mp hr
    have gt := sep h y hy z hz
    have le := triangle y x z
    rw [symmDiff_comm y x] at le
    omega
  hit := by
    intro s i
    obtain ⟨r,h⟩ := exists_ne s
    obtain ⟨x,hx⟩ := ne r
    obtain ⟨y,hy,eq⟩ := nearest (A s) (ne s) x
    have gt := sep h x hx y hy
    exact shell (A s) (ne s) x i.val (by omega)

theorem ofHamming_cost_le (s : S) (x : Finset ι) (n : ℕ) :
    (ofHamming t A ne sep).cost s x ≤ n ↔ ∃ y ∈ A s, (x ∆ y).card ≤ n :=
  distance_le (A s) (ne s) x n

assert_kernel_only nearest
assert_kernel_only distance_le
assert_kernel_only shell
assert_kernel_only ofHamming
assert_kernel_only ofHamming_cost_le
end TetraStereo.Combinatorics.Universal.Noise.Layers
