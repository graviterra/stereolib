import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import TetraStereo.KernelOnly

/-! # Matching two independently conditioned lists along a cut

A boundary value is an element of an additive commutative group. The
application supplies the quotient by reversal and identifies the target
coset with this group. Each index is a choice of lift, so a repeated
value within a list can matter even before the two lists are combined.
-/

namespace TetraStereo.Combinatorics.ContactFactorSeam

open Function

variable {A B C G : Type*} [AddCommGroup G]

def overlay (a : A → G) (b : B → G) (p : A × B) : G := a p.1 + b p.2

def occurs (a : A → G) (d : G) : Prop := ∃ x x', a x - a x' = d

def separated (a : A → G) (b : B → G) : Prop :=
  ∀ d, occurs a d → occurs b d → d = 0

/-- The order of the two right indices is reversed in the difference. -/
theorem collision (a : A → G) (b : B → G) (x x' : A) (y y' : B) :
    overlay a b (x, y) = overlay a b (x', y') ↔ a x - a x' = b y' - b y := by
  rw [sub_eq_sub_iff_add_eq_add, add_comm (b y')]
  rfl

/-- This formulation also applies when one list is empty. -/
theorem injective_iff_pairs (a : A → G) (b : B → G) :
    Injective (overlay a b) ↔
      ∀ x x' y y', a x - a x' = b y' - b y → x = x' ∧ y = y' := by
  constructor
  · intro h x x' y y' he
    exact Prod.mk.inj (h ((collision a b x x' y y').mpr he))
  · rintro h ⟨x, y⟩ ⟨x', y'⟩ he
    obtain ⟨rfl, rfl⟩ := h x x' y y' ((collision a b x x' y y').mp he)
    rfl

/-- With both lists inhabited, uniqueness is equivalent to individual
injectivity and the absence of a common nonzero difference. -/
theorem injective_iff [Nonempty A] [Nonempty B] (a : A → G) (b : B → G) :
    Injective (overlay a b) ↔ Injective a ∧ Injective b ∧ separated a b := by
  rw [injective_iff_pairs]
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty A›
    obtain ⟨y₀⟩ := ‹Nonempty B›
    refine ⟨fun x x' he => (h x x' y₀ y₀ (by rw [he, sub_self, sub_self])).1,
      fun y y' he => (h x₀ x₀ y y' (by rw [he, sub_self, sub_self])).2, ?_⟩
    rintro d ⟨x, x', hx⟩ ⟨y', y, hy⟩
    rw [← hx, (h x x' y y' (hx.trans hy.symm)).1, sub_self]
  · rintro ⟨ha, hb, sep⟩ x x' y y' he
    have z := sep _ ⟨x, x', rfl⟩ ⟨y', y, he.symm⟩
    exact ⟨ha (sub_eq_zero.mp z), hb (sub_eq_zero.mp (he.symm.trans z)).symm⟩

variable [Fintype G] [Fintype A] [Fintype B]

/-- The product count is the only additional requirement for exact coverage.
Surjectivity automatically supplies both nonempty lists. -/
theorem bijective_iff (a : A → G) (b : B → G) :
    Bijective (overlay a b) ↔
      Injective a ∧ Injective b ∧ separated a b ∧
      Fintype.card A * Fintype.card B = Fintype.card G := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, _⟩ := h.2 0
    letI : Nonempty A := ⟨x⟩
    letI : Nonempty B := ⟨y⟩
    obtain ⟨ha, hb, sep⟩ := (injective_iff a b).mp h.1
    exact ⟨ha, hb, sep, by simpa only [Fintype.card_prod] using Fintype.card_of_bijective h⟩
  · rintro ⟨ha, hb, sep, size⟩
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
      rw [Fintype.card_prod, size]⟩
    apply (injective_iff_pairs a b).mpr
    intro x x' y y' he
    have z := sep _ ⟨x, x', rfl⟩ ⟨y', y, he.symm⟩
    exact ⟨ha (sub_eq_zero.mp z), hb (sub_eq_zero.mp (he.symm.trans z)).symm⟩

/-- An injective replacement of equal size can use any subset of the old
partner's differences. Its values need not be a subset of the old values. -/
theorem replace_right [Fintype C] (a : A → G) (b : B → G) (c : C → G)
    (full : Bijective (overlay a b)) (single : Injective c)
    (size : Fintype.card C = Fintype.card B)
    (allowed : ∀ d, occurs c d → occurs b d) :
    Bijective (overlay a c) := by
  obtain ⟨ha, _, sep, total⟩ := (bijective_iff a b).mp full
  exact (bijective_iff a c).mpr
    ⟨ha, single, fun d hd hc => sep d hd (allowed d hc), by rw [size, total]⟩

section Families

variable {X Y : Type*} {L : X → Type*} {R : Y → Type*}
    [∀ x, Fintype (L x)] [∀ y, Fintype (R y)]

/-- The internal readings can index different lift types. Independent
choice of readings permits one test on the unions of their differences. -/
theorem all_fibers [Nonempty X] [Nonempty Y]
    (a : ∀ x, L x → G) (b : ∀ y, R y → G) :
    (∀ x y, Bijective (overlay (a x) (b y))) ↔
      (∀ x, Injective (a x)) ∧ (∀ y, Injective (b y)) ∧
      (∀ d, (∃ x, occurs (a x) d) → (∃ y, occurs (b y) d) → d = 0) ∧
      (∀ x y, Fintype.card (L x) * Fintype.card (R y) = Fintype.card G) := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have facts := fun x y => (bijective_iff _ _).mp (h x y)
    refine ⟨fun x => (facts x y₀).1, fun y => (facts x₀ y).2.1, ?_,
      fun x y => (facts x y).2.2.2⟩
    rintro d ⟨x, hx⟩ ⟨y, hy⟩
    exact (facts x y).2.2.1 d hx hy
  · rintro ⟨ha, hb, sep, size⟩ x y
    exact (bijective_iff _ _).mpr
      ⟨ha x, hb y, fun d hx hy => sep d ⟨x, hx⟩ ⟨y, hy⟩, size x y⟩

/-- Exact coverage for independent readings forces constant fiber sizes
on each side, even if the lift types depend on their internal reading. -/
theorem constant_sizes (a : ∀ x, L x → G) (b : ∀ y, R y → G)
    (full : ∀ x y, Bijective (overlay (a x) (b y))) (x x' : X) (y y' : Y) :
    Fintype.card (L x) = Fintype.card (L x') ∧
      Fintype.card (R y) = Fintype.card (R y') := by
  obtain ⟨⟨u, v⟩, _⟩ := (full x y).2 0
  have total := fun i j => ((bijective_iff _ _).mp (full i j)).2.2.2
  exact ⟨Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨v⟩)
      ((total x y).trans (total x' y).symm),
    Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨u⟩)
      ((total x y).trans (total x y').symm)⟩

end Families
end TetraStereo.Combinatorics.ContactFactorSeam

assert_kernel_only TetraStereo.Combinatorics.ContactFactorSeam.collision
assert_kernel_only TetraStereo.Combinatorics.ContactFactorSeam.injective_iff_pairs
assert_kernel_only TetraStereo.Combinatorics.ContactFactorSeam.injective_iff
assert_kernel_only TetraStereo.Combinatorics.ContactFactorSeam.bijective_iff
assert_kernel_only TetraStereo.Combinatorics.ContactFactorSeam.replace_right
assert_kernel_only TetraStereo.Combinatorics.ContactFactorSeam.all_fibers
assert_kernel_only TetraStereo.Combinatorics.ContactFactorSeam.constant_sizes
