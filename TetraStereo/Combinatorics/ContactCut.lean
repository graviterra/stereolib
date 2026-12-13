import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import TetraStereo.KernelOnly

/-! # Integer precision at a cut

A left and a right realization may be combined precisely when their integer
partial sums cancel. Accepted pairs for which the two crossed pairs cannot
both be accepted require distinct left sums. A shared parity cuts the
capacity of the interval from 2B+1 to B+1. For a signed sum of fixed integer
arm heights, this parity is automatic.
-/

namespace TetraStereo.Combinatorics.ContactCut

open Finset

variable {X Y L R J : Type*}

/-- The two sides are independent except for the sum equation. The types
L and R may encode arbitrary local restrictions and nonunique lifts. -/
def Realizes (P : X → Y → Prop) (left : L → X) (right : R → Y)
    (A : L → ℤ) (C : R → ℤ) : Prop :=
  ∀ x y, P x y ↔ ∃ l r, left l = x ∧ right r = y ∧ A l + C r = 0

variable {P : X → Y → Prop} {left : L → X} {right : R → Y}
    {A : L → ℤ} {C : R → ℤ}

/-- Any witnesses for the accepted pairs produce an injection. It suffices
that at least one of the two crossed pairs is rejected at distinct indices. -/
theorem left_sums_injective (model : Realizes P left right A C) (x : J → X) (y : J → Y)
    (cross : ∀ i j, P (x i) (y j) → P (x j) (y i) → i = j)
    (l : J → L) (r : J → R)
    (witness : ∀ i, left (l i) = x i ∧ right (r i) = y i ∧ A (l i) + C (r i) = 0) :
    Function.Injective (fun i => A (l i)) := by
  intro i j eq
  change A (l i) = A (l j) at eq
  apply cross i j
  · exact (model _ _).mpr ⟨l i, r j, (witness i).1, (witness j).2.1, by
      rw [eq, (witness j).2.2]⟩
  · exact (model _ _).mpr ⟨l j, r i, (witness j).1, (witness i).2.1, by
      rw [← eq, (witness i).2.2]⟩

/-- Choose one witness for each accepted pair, without assuming a canonical
left sum for either of its observed parts. -/
theorem distinct_sums (model : Realizes P left right A C) (x : J → X) (y : J → Y)
    (accepted : ∀ i, P (x i) (y i))
    (cross : ∀ i j, P (x i) (y j) → P (x j) (y i) → i = j) :
    ∃ l : J → L, Function.Injective (fun i => A (l i)) ∧ ∀ i, left (l i) = x i := by
  have existsPair (i : J) := (model _ _).mp (accepted i)
  let l := fun i => Classical.choose (existsPair i)
  let r := fun i => Classical.choose (Classical.choose_spec (existsPair i))
  have witness (i : J) : left (l i) = x i ∧ right (r i) = y i ∧ A (l i) + C (r i) = 0 :=
    Classical.choose_spec (Classical.choose_spec (existsPair i))
  exact ⟨l, left_sums_injective model x y cross l r witness, fun i => (witness i).1⟩

/-- Translate to a nonnegative interval and divide by two. This works for
either parity, including when the lower endpoint is unattained. -/
theorem parity_capacity [Fintype J] (B : ℕ) (f : J → ℤ) (inj : Function.Injective f)
    (bound : ∀ i, -(B : ℤ) ≤ f i ∧ f i ≤ B)
    (same : ∀ i j, f i % 2 = f j % 2) : Fintype.card J ≤ B + 1 := by
  let code : J → Fin (B + 1) := fun i =>
    ⟨(f i + B).toNat / 2, by have := bound i; omega⟩
  have unique : Function.Injective code := by
    intro i j eq
    have e : (f i + B).toNat / 2 = (f j + B).toNat / 2 := congrArg Fin.val eq
    have hi := bound i
    have hj := bound j
    have parity := same i j
    apply inj
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code unique

theorem cut_bound [Fintype J] (model : Realizes P left right A C)
    (x : J → X) (y : J → Y) (accepted : ∀ i, P (x i) (y i))
    (cross : ∀ i j, P (x i) (y j) → P (x j) (y i) → i = j)
    (B : ℕ) (bound : ∀ l, -(B : ℤ) ≤ A l ∧ A l ≤ B) (same : ∀ l k, A l % 2 = A k % 2) :
    Fintype.card J ≤ B + 1 := by
  obtain ⟨l, inj, _⟩ := distinct_sums model x y accepted cross
  exact parity_capacity B _ inj (fun i => bound (l i)) (fun i j => same (l i) (l j))

/-- All labels occur on both sides, and admissibility means equality of
labels. This includes matching syndromes at a cut of a binary linear code. -/
theorem label_bound [Fintype J] (a : X → J) (b : Y → J)
    (ontoA : Function.Surjective a) (ontoB : Function.Surjective b)
    (model : Realizes (fun x y => a x = b y) left right A C)
    (B : ℕ) (bound : ∀ l, -(B : ℤ) ≤ A l ∧ A l ≤ B) (same : ∀ l k, A l % 2 = A k % 2) :
    Fintype.card J ≤ B + 1 := by
  let x := fun i => Classical.choose (ontoA i)
  let y := fun i => Classical.choose (ontoB i)
  have hx (i) : a (x i) = i := Classical.choose_spec (ontoA i)
  have hy (i) : b (y i) = i := Classical.choose_spec (ontoB i)
  exact cut_bound model x y (fun i => (hx i).trans (hy i).symm)
    (fun i j h _ => (hx i).symm.trans (h.trans (hy j))) B bound same

/-- At this abstract level the capacity is attained by equality labels
with left sums -B, -B+2, ..., B and opposite right sums. -/
theorem sharp (B : ℕ) :
    ∃ f : Fin (B + 1) → ℤ, Realizes Eq id id f (fun i => -f i) ∧
      (∀ i, -(B : ℤ) ≤ f i ∧ f i ≤ B) ∧ ∀ i j, f i % 2 = f j % 2 := by
  let f := fun i : Fin (B + 1) => 2 * (i.val : ℤ) - B
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · rintro rfl
      exact ⟨x, x, rfl, rfl, add_neg_cancel _⟩
    · rintro ⟨l, r, rfl, rfl, eq⟩
      change l = r
      dsimp [f] at eq
      omega
  · intro i
    dsimp [f]
    omega
  · intro i j
    dsimp [f]
    omega

section Arms

variable {F : Type*} [Fintype F]

def signedSum (h : F → ℤ) (signs : L → F → Bool) (l : L) : ℤ :=
  ∑ i, if signs l i then h i else -h i

theorem signed_parity (h : F → ℤ) (signs : L → F → Bool) (l : L) :
    signedSum h signs l % 2 = (∑ i, h i) % 2 := by
  have eq : signedSum h signs l = (∑ i, h i) -
      2 * ∑ i, if signs l i then 0 else h i := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  rw [eq]
  omega

theorem signed_bound (h : F → ℤ) (signs : L → F → Bool) (M : ℕ)
    (heights : ∀ i, -(M : ℤ) ≤ h i ∧ h i ≤ M) (l : L) :
    -((Fintype.card F * M : ℕ) : ℤ) ≤ signedSum h signs l ∧
      signedSum h signs l ≤ ((Fintype.card F * M : ℕ) : ℤ) := by
  have bounds (i : F) :
      -(M : ℤ) ≤ (if signs l i then h i else -h i) ∧
      (if signs l i then h i else -h i) ≤ (M : ℤ) := by
    have := heights i
    split <;> omega
  have lo := sum_le_sum (s := univ) (fun i _ => (bounds i).1)
  have hi := sum_le_sum (s := univ) (fun i _ => (bounds i).2)
  simpa [signedSum, sum_const, nsmul_eq_mul] using And.intro lo hi

/-- Two arms per site. No restriction on the right sum is needed. -/
theorem arm_cut_bound [Fintype J] {s : ℕ} (h : Fin (2 * s) → ℤ)
    (signs : L → Fin (2 * s) → Bool) (M : ℕ)
    (heights : ∀ i, -(M : ℤ) ≤ h i ∧ h i ≤ M)
    (model : Realizes P left right (signedSum h signs) C)
    (x : J → X) (y : J → Y) (accepted : ∀ i, P (x i) (y i))
    (cross : ∀ i j, P (x i) (y j) → P (x j) (y i) → i = j) :
    Fintype.card J ≤ 2 * s * M + 1 := by
  have bound := signed_bound h signs M heights
  rw [Fintype.card_fin] at bound
  exact cut_bound model x y accepted cross _ bound
    (fun l k => (signed_parity h signs l).trans (signed_parity h signs k).symm)

/-- If all binary syndromes on r bits are available on each side, matching
them forces exponential precision relative to the number of left arms. -/
theorem syndrome_precision {s r : ℕ} (h : Fin (2 * s) → ℤ)
    (signs : L → Fin (2 * s) → Bool) (M : ℕ)
    (heights : ∀ i, -(M : ℤ) ≤ h i ∧ h i ≤ M)
    (a : X → Fin r → Bool) (b : Y → Fin r → Bool)
    (ontoA : Function.Surjective a) (ontoB : Function.Surjective b)
    (model : Realizes (fun x y => a x = b y) left right (signedSum h signs) C) :
    2 ^ r ≤ 2 * s * M + 1 := by
  have bound := signed_bound h signs M heights
  rw [Fintype.card_fin] at bound
  have count := label_bound a b ontoA ontoB model _ bound
    (fun l k => (signed_parity h signs l).trans (signed_parity h signs k).symm)
  rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at count

end Arms

assert_kernel_only TetraStereo.Combinatorics.ContactCut.left_sums_injective
assert_kernel_only TetraStereo.Combinatorics.ContactCut.distinct_sums
assert_kernel_only TetraStereo.Combinatorics.ContactCut.parity_capacity
assert_kernel_only TetraStereo.Combinatorics.ContactCut.cut_bound
assert_kernel_only TetraStereo.Combinatorics.ContactCut.label_bound
assert_kernel_only TetraStereo.Combinatorics.ContactCut.sharp
assert_kernel_only TetraStereo.Combinatorics.ContactCut.signed_parity
assert_kernel_only TetraStereo.Combinatorics.ContactCut.signed_bound
assert_kernel_only TetraStereo.Combinatorics.ContactCut.arm_cut_bound
assert_kernel_only TetraStereo.Combinatorics.ContactCut.syndrome_precision

end TetraStereo.Combinatorics.ContactCut
