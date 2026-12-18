import TetraStereo.Combinatorics.UniversalMolClarSixCurveSplice

/-! # Multilinear response functions and single-site slices
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Function
variable {J : Type*} {i : J} {L : List J}

abbrev Pair := Bool → ℂ
abbrev Rows (J : Type*) := J → Pair
abbrev Family (J : Type*) := Rows J → ℂ

def pair (a b : ℂ) : Pair := fun t => if t then b else a

structure Multi (L : List J) (f : Family J) : Prop where
  depends : ∀ x y : Rows J, (∀ j ∈ L, x j = y j) → f x = f y
  linear : ∀ j ∈ L, ∀ (x : Rows J) (p q : Pair) (a b : ℂ),
    f (update x j (a • p + b • q)) = a * f (update x j p) + b * f (update x j q)

def slice (i : J) (r : Pair) : Family J →ₗ[ℂ] Family J where
  toFun f := fun x => f (update x i r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_at (i : J) (r : Pair) (f : Family J) (x : Rows J) :
    slice i r f x = f (update x i r) := rfl

variable {f : Family J}

theorem Multi.drop (h : Multi (i::L) f) (n : i ∉ L) (r : Pair) :
    Multi L (slice i r f) := by
  constructor
  · intro x y e
    apply h.depends
    intro j m
    rcases List.mem_cons.mp m with rfl|u
    · simp
    have b : j ≠ i := fun t => n (t ▸ u)
    rw [update_of_ne b,update_of_ne b,e _ u]
  intro j m x p q a b
  have e : j ≠ i := fun t => n (t ▸ m)
  simp only [slice_at,update_comm e]
  exact h.linear _ (.tail _ m) _ _ _ _ _

theorem Multi.show_row (h : Multi (i::L) f) (x : Rows J) (r : Pair) :
    f (update x i r) =
      r false * (slice i (pair 1 0) f x) + r true * (slice i (pair 0 1) f x) := by
  have e : r false • pair 1 0 + r true • pair 0 1 = r := by
    funext b
    cases b <;> simp [pair]
  have u := h.linear i (.head _) x (pair 1 0) (pair 0 1) (r false) (r true)
  rw [e] at u
  exact u

theorem Multi.detect (h : Multi (i::L) f) (u : slice i (pair 1 0) f = 0)
    (v : slice i (pair 0 1) f = 0) : f = 0 := by
  funext x
  have e := h.show_row x (x i)
  simpa [u,v] using e

theorem Multi.combine_at (h : Multi (i::L) f) (r s : ℕ) (x : Rows J) :
    f (update x i (pair r s)) =
      combine (slice i (pair 1 0)) (slice i (pair 0 1)) r s f x := by
  rw [h.show_row]
  rfl

assert_kernel_only Multi.drop
assert_kernel_only Multi.detect
assert_kernel_only Multi.combine_at
end
end TetraStereo.Clar.Six.Curve
