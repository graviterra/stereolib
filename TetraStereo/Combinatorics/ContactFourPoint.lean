import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.NormNum
import TetraStereo.KernelOnly

/-! # Four-point relations in a normalized sign section

A bit records a negative arm. When the column product is positive,
subtracting the fourth solution before halving gives a normalized
solution. This puts the ordinary indicator half-sum in the generated
integer lattice even before saturation. A positive product on every
solution forces even intersections of the two differences.
-/

namespace TetraStereo.Combinatorics.ContactFourPoint

variable {I : Type*}

def sign (a : I → Bool) : I → ℝ := fun i => if a i then -1 else 1

def indicator (a : I → Bool) : I → ℤ := fun i => (a i).toNat

def normalized (V : Submodule ℝ (I → ℝ)) (p : I) : Set (I → Bool) :=
  {a | a p = false ∧ sign a ∈ V}

/-- The integer span of the indicators alone. -/
def generated (V : Submodule ℝ (I → ℝ)) (p : I) : Submodule ℤ (I → ℤ) :=
  Submodule.span ℤ (indicator '' normalized V p)

def diff (a b : I → Bool) : I → Bool := fun i => a i ^^ b i

def four (a b c d : I → Bool) : Prop :=
  ∀ i, (a i ^^ b i ^^ c i) = d i

/-- Translate to the first corner, intersect both differences and translate back. -/
def corner (a b c : I → Bool) : I → Bool :=
  fun i => a i ^^ (diff a b i && diff a c i)

variable {a b c d : I → Bool} {V : Submodule ℝ (I → ℝ)} {p : I}

theorem four_iff_product :
    four a b c d ↔ ∀ i, sign a i * sign b i * sign c i * sign d i = 1 := by
  unfold four sign
  apply forall_congr'
  intro i
  cases a i <;> cases b i <;> cases c i <;> cases d i <;> norm_num

theorem sign_half (h : four a b c d) :
    sign (corner a b c) = (1 / 2 : ℝ) • (sign a + sign b + sign c - sign d) := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, sign, corner, diff]
  rcases Bool.eq_false_or_eq_true (a i) with ea | ea <;>
    rcases Bool.eq_false_or_eq_true (b i) with eb | eb <;>
    rcases Bool.eq_false_or_eq_true (c i) with ec | ec <;> norm_num [← h i, ea, eb, ec]

theorem normalized_half (ha : a ∈ normalized V p) (hb : b ∈ normalized V p)
    (hc : c ∈ normalized V p) (hd : d ∈ normalized V p) (h : four a b c d) :
    corner a b c ∈ normalized V p := by
  constructor
  · change corner a b c p = false
    simp [corner, diff, ha.1, hb.1, hc.1]
  · rw [sign_half h]
    exact V.smul_mem _ (V.sub_mem (V.add_mem (V.add_mem ha.2 hb.2) hc.2) hd.2)

theorem indicator_half (h : four a b c d) :
    indicator a + indicator b + indicator c - indicator d =
      (2 : ℤ) • indicator (corner a b c) := by
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, indicator, corner, diff]
  rw [← h i]
  cases a i <;> cases b i <;> cases c i <;> decide

/-- The witness is already a sum of two generators. -/
theorem generated_half (ha : a ∈ normalized V p) (hb : b ∈ normalized V p)
    (hc : c ∈ normalized V p) (hd : d ∈ normalized V p) (h : four a b c d) :
    ∃ y ∈ generated V p,
      indicator a + indicator b + indicator c + indicator d = (2 : ℤ) • y := by
  refine ⟨indicator (corner a b c) + indicator d, ?_, ?_⟩
  · exact (generated V p).add_mem
      (Submodule.subset_span ⟨_, normalized_half ha hb hc hd h, rfl⟩)
      (Submodule.subset_span ⟨_, hd, rfl⟩)
  · rw [smul_add, ← indicator_half h, two_smul, ← add_assoc, sub_add_cancel]

/-- For a parallelogram based at zero the intersection itself is a solution. -/
theorem intersection_mem (h0 : (fun _ => false) ∈ normalized V p)
    (hb : b ∈ normalized V p) (hc : c ∈ normalized V p)
    (hd : diff b c ∈ normalized V p) :
    (fun i => b i && c i) ∈ normalized V p := by
  have h : four (fun _ => false) b c (diff b c) := by simp [four, diff]
  have e : corner (fun _ => false) b c = (fun i => b i && c i) := by
    funext i
    simp [corner, diff]
  rw [← e]
  exact normalized_half h0 hb hc hd h

variable [Fintype I]

def overlap (x y : I → Bool) : ℕ := ∑ i, (x i && y i).toNat

/-- The relative product of the new and first sign rows gives the
parity character of the overlap of the two differences. -/
theorem overlap_product (a b c : I → Bool) :
    (-1 : ℝ) ^ overlap (diff a b) (diff a c) =
      (∏ i, sign (corner a b c) i) * (∏ i, sign a i) := by
  unfold overlap
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold sign corner diff
  cases a i <;> cases b i <;> cases c i <;> norm_num

theorem even_overlap (positive : ∀ x ∈ normalized V p, (∏ i, sign x i) = 1)
    (ha : a ∈ normalized V p) (hb : b ∈ normalized V p)
    (hc : c ∈ normalized V p) (hd : d ∈ normalized V p) (h : four a b c d) :
    Even (overlap (diff a b) (diff a c)) := by
  apply (neg_one_pow_eq_one_iff_even (show (-1 : ℝ) ≠ 1 by norm_num)).mp
  rw [overlap_product, positive _ (normalized_half ha hb hc hd h), positive _ ha, one_mul]

/-- For fixed displacement x the binary dot product with x is constant
on all starting points of pairs in the section at displacement x. -/
theorem dot_constant (positive : ∀ y ∈ normalized V p, (∏ i, sign y i) = 1)
    (x : I → Bool) (ha : a ∈ normalized V p) (hb : b ∈ normalized V p)
    (hax : diff a x ∈ normalized V p) (hbx : diff b x ∈ normalized V p) :
    overlap x a % 2 = overlap x b % 2 := by
  have plane : four a (diff a x) b (diff b x) := by
    intro i
    unfold diff
    cases a i <;> cases b i <;> cases x i <;> decide
  have e := even_overlap positive ha hax hb hbx plane
  have cancel : diff a (diff a x) = x := by
    funext i
    unfold diff
    cases a i <;> cases x i <;> decide
  rw [cancel] at e
  have identity : overlap x a + overlap x b =
      overlap x (diff a b) + 2 * overlap x (fun i => a i && b i) := by
    unfold overlap
    rw [two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [diff]
    cases a i <;> cases b i <;> cases x i <;> decide
  obtain ⟨k, hk⟩ := e
  omega

end TetraStereo.Combinatorics.ContactFourPoint

assert_kernel_only TetraStereo.Combinatorics.ContactFourPoint.four_iff_product
assert_kernel_only TetraStereo.Combinatorics.ContactFourPoint.sign_half
assert_kernel_only TetraStereo.Combinatorics.ContactFourPoint.normalized_half
assert_kernel_only TetraStereo.Combinatorics.ContactFourPoint.indicator_half
assert_kernel_only TetraStereo.Combinatorics.ContactFourPoint.generated_half
assert_kernel_only TetraStereo.Combinatorics.ContactFourPoint.intersection_mem
assert_kernel_only TetraStereo.Combinatorics.ContactFourPoint.overlap_product
assert_kernel_only TetraStereo.Combinatorics.ContactFourPoint.even_overlap
assert_kernel_only TetraStereo.Combinatorics.ContactFourPoint.dot_constant
