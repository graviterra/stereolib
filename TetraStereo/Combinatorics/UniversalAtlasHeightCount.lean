import TetraStereo.Combinatorics.UniversalAtlasHeight
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A sign per further off-plane label

We count distinct completed distance tables. The labels are fixed and the
placements are injective. The fiber does not count Cartesian poses or orders
of the same table. The bound accounts for planar labels and the reference.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Height
open HexagonStrip

noncomputable section

variable {I : Type} {a b c r : I} {p q : I → V}

def Fiber (p : I → V) (a b c : I) :=
  {D : I → I → ℝ // ∃ q : I → V, Rows a b c p q ∧ Function.Injective q ∧ table q = D}

abbrev Slots (p : I → V) (a b c r : I) :=
  {i : I // i ≠ r ∧ vol p a b c i ≠ 0}

def Fiber.pose (D : Fiber p a b c) : I → V := D.property.choose

theorem Fiber.rows (D : Fiber p a b c) : Rows a b c p D.pose := D.property.choose_spec.1

theorem Fiber.injective (D : Fiber p a b c) : Function.Injective D.pose :=
  D.property.choose_spec.2.1

theorem Fiber.dist (D : Fiber p a b c) : table D.pose = D.val :=
  D.property.choose_spec.2.2

def Fiber.code (D : Fiber p a b c) (r : I) (i : Slots p a b c r) :=
  side D.pose a b c r i.val

theorem Rows.not_zero (h : Rows a b c p q) {i : I} (nz : vol p a b c i ≠ 0) :
    vol q a b c i ≠ 0 := by
  intro z
  have e := h.squared i
  rw [z] at e
  exact nz (sq_eq_zero_iff.mp (by simpa using e))

theorem code_injective (pos : 0 < area p a b c) (ref : vol p a b c r ≠ 0) :
    Function.Injective (fun D : Fiber p a b c => D.code r) := by
  intro D E eq
  apply Subtype.ext
  rw [← D.dist,← E.dist]
  apply identified_nonflat (D.rows.symm.trans E.rows) (D.rows.area_eq ▸ pos) (D.rows.not_zero ref)
  intro i ne nz
  exact congrFun eq ⟨i,ne,D.rows.symm.not_zero nz⟩

theorem upper [Finite I] (pos : 0 < area p a b c) (ref : vol p a b c r ≠ 0) :
    Nat.card (Fiber p a b c) ≤ 2 ^ Nat.card (Slots p a b c r) := by
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ (code_injective pos ref)

theorem planar_unique (pos : 0 < area p a b c) (flat : ∀ i, vol p a b c i = 0) :
    Subsingleton (Fiber p a b c) := by
  constructor
  intro D E
  apply Subtype.ext
  rw [← D.dist,← E.dist,← planar D.rows pos flat,← planar E.rows pos flat]

assert_kernel_only code_injective
assert_kernel_only upper
assert_kernel_only planar_unique
end
end TetraStereo.Combinatorics.UniversalStereo.Atlas.Height
