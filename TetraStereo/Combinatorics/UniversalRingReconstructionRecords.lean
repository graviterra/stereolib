import TetraStereo.KernelOnly
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Reconstructing multiplication on anonymous branches

Only the list of tokens, a chosen origin and a Boolean test comparing
two ordered pairs enter the algorithm. A group appears in the correctness
specification. The decoder is a finite search and uses no group operations.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Recover
variable {B H K : Type}

structure Records (B : Type) where
  items : List B
  origin : B
  same : B → B → B → B → Bool

namespace Records
variable (R : Records B)

def complete (a b c : B) : B :=
  (R.items.find? (R.same a b c)).getD R.origin

def product (a b : B) : B := R.complete R.origin a b
def inverse (a : B) : B := R.complete a R.origin R.origin

/-- This certificate contains no data beyond properties of the input. -/
structure Sound : Prop where
  assoc : ∀ a b c, R.product (R.product a b) c = R.product a (R.product b c)
  left : ∀ a, R.product R.origin a = a
  cancel : ∀ a, R.product (R.inverse a) a = R.origin

def decoded (ok : R.Sound) : Group B :=
  letI : One B := ⟨R.origin⟩
  letI : Mul B := ⟨R.product⟩
  letI : Inv B := ⟨R.inverse⟩
  Group.ofLeftAxioms ok.assoc ok.left ok.cancel

variable [Group H]

/-- Right translation of all hidden labels does not change the records. -/
structure Explains (l : B ≃ H) : Prop where
  full : ∀ x, x ∈ R.items
  pair : ∀ a b c d, R.same a b c d = true ↔ l b * (l a)⁻¹ * l c = l d

variable {R} {l : B ≃ H} (h : R.Explains l)
include h

theorem solved (a b c : B) :
    l (R.complete a b c) = l b * (l a)⁻¹ * l c := by
  obtain ⟨d,e⟩ := l.surjective (l b * (l a)⁻¹ * l c)
  have found := List.find?_isSome.mpr
    (show ∃ x ∈ R.items, R.same a b c x = true from ⟨d,h.full d,(h.pair a b c d).mpr e.symm⟩)
  unfold complete
  cases eq : R.items.find? (R.same a b c) with
  | none => simp [eq] at found
  | some v => exact ((h.pair a b c v).mp (List.find?_some eq)).symm

def normalize (R : Records B) (l : B ≃ H) : B ≃ H where
  toFun b := l b * (l R.origin)⁻¹
  invFun g := l.symm (g * l R.origin)
  left_inv b := by simp
  right_inv g := by simp

theorem mul (a b : B) :
    R.normalize l (R.product a b) = R.normalize l a * R.normalize l b := by
  change l (R.complete R.origin a b) * _ = _ * _
  rw [solved h]
  simp only [normalize,Equiv.coe_fn_mk,mul_assoc]

theorem inv (a : B) :
    R.normalize l (R.inverse a) = (R.normalize l a)⁻¹ := by
  change l (R.complete a R.origin R.origin) * _ = _
  rw [solved h]
  simp [normalize,mul_assoc]

theorem sound : R.Sound := by
  have one : R.normalize l R.origin = 1 := by simp [normalize]
  constructor
  · intro a b c
    apply (R.normalize l).injective
    rw [mul h,mul h,mul h,mul h,mul_assoc]
  · intro a
    apply (R.normalize l).injective
    rw [mul h,one,one_mul]
  · intro a
    apply (R.normalize l).injective
    rw [mul h,inv h,inv_mul_cancel,one]

def equivalence (h : R.Explains l) : letI := R.decoded (sound h); B ≃* H := by
  letI := R.decoded (sound h)
  exact { R.normalize l with map_mul' := mul h }

theorem unique [Group K] {r : B ≃ K} (h' : R.Explains r) : Nonempty (H ≃* K) :=
  by
    letI := R.decoded (sound h)
    exact ⟨(equivalence h).symm.trans (equivalence h')⟩

assert_kernel_only solved
assert_kernel_only mul
assert_kernel_only inv
assert_kernel_only sound
assert_kernel_only equivalence
assert_kernel_only unique

end Records
end TetraStereo.Combinatorics.RingBoundary.Recover
