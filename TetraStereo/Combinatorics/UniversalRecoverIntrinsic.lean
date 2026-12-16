import TetraStereo.KernelOnly
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

/-! # Return from unlike pairs detects the full stabilizer of a finite coloring -/
namespace TetraStereo.Combinatorics.Universal.Recover


namespace Intrinsic
variable {G C : Type*} [AddCommGroup G]

/-- Ordered pairs with different colors launch probes. No preferred site or
positive direction is part of the rule. T acts on displacements. -/
def Returns (w : G → C) (T : G →+ G) :=
  ∀ a b, w a ≠ w b → w (a + T (b-a)) = w a

/-- A test restricted to unlike colors detects all translations in the image.
If c = a + T d has a different color, the two launch maps coincide after
translating their second argument by r = T d − d. Translation by r then maps
the complement of a's color into itself and sends a into that same set. -/
theorem returns_iff [Finite G] (w : G → C) (T : G →+ G) :
    Returns w T ↔ ∀ a d, w (a + T d) = w a := by
  refine ⟨fun h a d => ?_,fun h a b _ => h a (b-a)⟩
  let c := a + T d
  let r := T d - d
  by_contra diff
  have ne : w c ≠ w a := diff
  have step (b : G) (hb : w (a + T (b-a)) = w a) : w (b+r) ≠ w a := by
    intro same
    have eq := h c (b+r) (fun e => ne (e.trans same))
    have id : c + T (b+r-c) = a + T (b-a) := by
      have e : b+r-c = (b-a)-d := by unfold c r; abel
      rw [e,map_sub]
      unfold c
      abel
    rw [id,hb] at eq
    exact ne eq.symm
  let U := {b : G // w b ≠ w a}
  let f : U → U := fun b => ⟨b.val+r,step b.val (h a b.val (Ne.symm b.property))⟩
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val e : i.val+r = j.val+r))
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective inj ⟨a+r,step a (by simp)⟩
  have ba : b.val = a := add_right_cancel (congrArg Subtype.val hb : b.val+r = a+r)
  exact b.property (congrArg w ba)

assert_kernel_only returns_iff
end Intrinsic
end TetraStereo.Combinatorics.Universal.Recover
