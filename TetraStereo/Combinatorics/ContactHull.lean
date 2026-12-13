import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Basic
import TetraStereo.Combinatorics.ContactMajority

/-! # Affine equations after a majority-closed restriction

Starting at an admissible reference, allow the varying coordinate blocks
to flip independently. Every binary affine equation on affine reports
holds on the original relation exactly when it holds on this enlarged
family. For reports given by lists of XOR factors, the criterion counts
each occurrence, including repetitions within and across reports.
-/

namespace TetraStereo.Combinatorics.ContactHull

open ContactMajority
open scoped Classical

variable {I J : Type*} {R : Set (I → Bool)} {x y : I → Bool}

noncomputable def flip (R : Set (I → Bool)) (i : I) (z : I → Bool) : I → Bool :=
  fun j => if SameBlock R i j then !z j else z j

/-- The reference with any finite sequence of varying blocks flipped. -/
inductive Free (R : Set (I → Bool)) (x : I → Bool) : (I → Bool) → Prop where
  | base : Free R x x
  | step {z : I → Bool} {i : I} : Free R x z → Varies R i → Free R x (flip R i z)

/-- Ternary XOR is an affine combination over the binary field. -/
def triple (a b c : I → Bool) : I → Bool := fun i => (a i ^^ b i) ^^ c i

def Affine (f : (I → Bool) → Bool) : Prop :=
  ∀ a b c, f (triple a b c) = ((f a ^^ f b) ^^ f c)

private theorem negate_eq : ∀ a b : Bool, ((!a) = b ↔ a ≠ b) := by decide

private theorem tracks (hx : x ∈ R) (hy : y ∈ R) {z : I → Bool} (free : Free R x z)
    {i j : I} (same : SameBlock R i j) : z i = y i ↔ z j = y j := by
  induction free with
  | base => exact same x hx y hy
  | @step w k _ _ ih =>
    have h : SameBlock R k i ↔ SameBlock R k j :=
      ⟨fun ki => (sameBlock_equivalence R).trans ki same,
        fun kj => (sameBlock_equivalence R).trans kj ((sameBlock_equivalence R).symm same)⟩
    by_cases hit : SameBlock R k j
    · simp only [flip, h, if_pos hit, negate_eq]
      exact not_congr ih
    · simpa only [flip, h, if_neg hit] using ih

theorem admissible_free [Fintype I] (hx : x ∈ R) (hy : y ∈ R) : Free R x y := by
  have matchSet (s : Finset I) : ∃ z, Free R x z ∧ ∀ i ∈ s, z i = y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, .base, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z, hz, old⟩ := ih
      by_cases eq : z i = y i
      · exact ⟨z, hz, by simpa only [Finset.forall_mem_insert] using And.intro eq old⟩
      have varies : Varies R i := by
        by_contra fixed
        have stable : ∀ w, Free R x w → w i = y i := by
          intro w hw
          induction hw with
          | base => exact by_contra fun h => fixed ⟨x, hx, y, hy, h⟩
          | @step v k _ vk ih =>
            have miss : ¬SameBlock R k i := by
              intro same
              obtain ⟨a, ha, b, hb, diff⟩ := vk
              exact fixed ⟨a, ha, b, hb, fun e => diff ((same a ha b hb).mpr e)⟩
            simpa only [flip, if_neg miss] using ih
        exact eq (stable z hz)
      refine ⟨flip R i z, .step hz varies, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [flip, if_pos ((sameBlock_equivalence R).refl _), negate_eq]
        exact eq
      · have miss : ¬SameBlock R i j :=
          fun same => eq ((tracks hx hy hz same).mpr (old j hj))
        simpa only [flip, if_neg miss] using old j hj
  obtain ⟨z, hz, all⟩ := matchSet Finset.univ
  have eq : z = y := funext fun i => all i (Finset.mem_univ i)
  exact eq ▸ hz

private theorem xor_mask : ∀ a b c : Bool,
    ((a ^^ b) ^^ c) = (if a ≠ b then !c else c) := by decide

/-- An affine equation true on the relation survives each varying block
flip everywhere, by applying ternary XOR to the isolated pair and any state. -/
theorem flip_invariant [Fintype I] (closed : Closed R) {f : (I → Bool) → Bool}
    (aff : Affine f) {b : Bool} (holds : ∀ z ∈ R, f z = b) (i : I)
    (varies : Varies R i) (z : I → Bool) : f (flip R i z) = f z := by
  obtain ⟨u, hu, v, hv, _, block⟩ := isolated_block closed i varies
  have eq : triple u v z = flip R i z := by
    funext j
    simp only [triple, xor_mask, block j, flip]
  rw [← eq, aff, holds u hu, holds v hv]
  simp

theorem affine_iff_free [Fintype I] (closed : Closed R) (hx : x ∈ R)
    {f : (I → Bool) → Bool} (aff : Affine f) (b : Bool) :
    (∀ z ∈ R, f z = b) ↔ ∀ z, Free R x z → f z = b := by
  constructor
  · intro holds z free
    induction free with
    | base => exact holds x hx
    | @step w i _ varies ih => exact (flip_invariant closed aff holds i varies w).trans ih
  · exact fun holds z hz => holds z (admissible_free hx hz)

/-- An arbitrary family of affine reports has the same affine equations
before and after the block relaxation. -/
theorem report_hull [Fintype I] (closed : Closed R) (hx : x ∈ R)
    (report : (I → Bool) → J → Bool) (linear : ∀ j, Affine (fun z => report z j))
    {f : (J → Bool) → Bool} (aff : Affine f) (b : Bool) :
    (∀ z ∈ R, f (report z) = b) ↔ ∀ z, Free R x z → f (report z) = b := by
  apply affine_iff_free closed hx (f := fun z => f (report z)) _ b
  intro a u v
  have eq : report (triple a u v) = triple (report a) (report u) (report v) :=
    funext fun j => linear j a u v
  exact (congrArg f eq).trans (aff _ _ _)

def parity : List I → (I → Bool) → Bool
  | [], _ => false
  | i :: s, z => z i ^^ parity s z

private theorem reorder : ∀ a b c d e f : Bool,
    (((a ^^ b) ^^ c) ^^ ((d ^^ e) ^^ f)) = (((a ^^ d) ^^ (b ^^ e)) ^^ (c ^^ f)) := by
  decide

theorem parity_affine (s : List I) : Affine (parity s) := by
  intro a b c
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [parity, triple, ih]
    exact reorder _ _ _ _ _ _

/-- Occurrences in a block, counted with multiplicity. -/
noncomputable def hits (R : Set (I → Bool)) (i : I) : List I → ℕ
  | [] => 0
  | j :: s => if SameBlock R i j then hits R i s + 1 else hits R i s

private theorem xor_opposite : ∀ a b c : Bool,
    (((!a) ^^ b) = (a ^^ c) ↔ b ≠ c) := by decide

private theorem xor_same : ∀ a b c : Bool,
    ((a ^^ b) = (a ^^ c) ↔ b = c) := by decide

theorem parity_flip (R : Set (I → Bool)) (i : I) (s : List I) (z : I → Bool) :
    parity s (flip R i z) = parity s z ↔ Even (hits R i s) := by
  induction s with
  | nil => simp [parity, hits]
  | cons j s ih =>
    by_cases h : SameBlock R i j
    · rw [parity, parity, hits, if_pos h, show flip R i z j = !z j from if_pos h,
        xor_opposite, Nat.even_add_one]
      exact not_congr ih
    · rw [parity, parity, hits, if_neg h, show flip R i z j = z j from if_neg h, xor_same]
      exact ih

theorem parity_iff_even [Fintype I] (closed : Closed R) (hx : x ∈ R) (s : List I) (b : Bool) :
    (∀ z ∈ R, parity s z = b) ↔
      parity s x = b ∧ ∀ i, Varies R i → Even (hits R i s) := by
  constructor
  · intro holds
    exact ⟨holds x hx, fun i hi => (parity_flip R i s x).mp
      (flip_invariant closed (parity_affine s) holds i hi x)⟩
  · rintro ⟨base, even⟩
    apply (affine_iff_free closed hx (parity_affine s) b).mpr
    intro z free
    induction free with
    | base => exact base
    | @step w i _ hi ih => exact ((parity_flip R i s w).mpr (even i hi)).trans ih

private theorem parity_append (s t : List I) (z : I → Bool) :
    parity (s ++ t) z = (parity s z ^^ parity t z) := by
  induction s with
  | nil => simp [parity]
  | cons i s ih => simp only [List.cons_append, parity, ih, Bool.xor_assoc]

theorem flatten_reports (m : J → List I) (reports : List J) (z : I → Bool) :
    parity reports (fun j => parity (m j) z) = parity (reports.flatMap m) z := by
  induction reports with
  | nil => rfl
  | cons j s ih => rw [parity, ih, List.flatMap_cons, parity_append]

/-- Exact test for any equation on the reported XORs. -/
theorem report_equation_iff [Fintype I] (closed : Closed R) (hx : x ∈ R)
    (m : J → List I) (reports : List J) (b : Bool) :
    (∀ z ∈ R, parity reports (fun j => parity (m j) z) = b) ↔
      parity reports (fun j => parity (m j) x) = b ∧
        ∀ i, Varies R i → Even (hits R i (reports.flatMap m)) := by
  simp only [flatten_reports]
  exact parity_iff_even closed hx _ _

assert_kernel_only TetraStereo.Combinatorics.ContactHull.admissible_free
assert_kernel_only TetraStereo.Combinatorics.ContactHull.flip_invariant
assert_kernel_only TetraStereo.Combinatorics.ContactHull.affine_iff_free
assert_kernel_only TetraStereo.Combinatorics.ContactHull.report_hull
assert_kernel_only TetraStereo.Combinatorics.ContactHull.parity_affine
assert_kernel_only TetraStereo.Combinatorics.ContactHull.parity_flip
assert_kernel_only TetraStereo.Combinatorics.ContactHull.parity_iff_even
assert_kernel_only TetraStereo.Combinatorics.ContactHull.flatten_reports
assert_kernel_only TetraStereo.Combinatorics.ContactHull.report_equation_iff

end TetraStereo.Combinatorics.ContactHull
