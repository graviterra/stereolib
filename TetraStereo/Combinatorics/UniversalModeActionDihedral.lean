import TetraStereo.Combinatorics.UniversalModeAction
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Ring

/-! # The dihedral action on a twelve-site cycle

A rotation adds an offset. A reflection reverses orientation after
the offset is added. The group has order 24, so the arity guarantee
for all-equal pattern counts is six. This is an upper bound.
-/
namespace TetraStereo.Combinatorics.Universal.Mode.Action

variable {n : ℕ}

def polygonMove : DihedralGroup n → ZMod n → ZMod n
  | .r i,x => i+x
  | .sr i,x => -(i+x)

scoped instance polygonAction : MulAction (DihedralGroup n) (ZMod n) where
  smul := polygonMove
  one_smul := by
    intro x
    change polygonMove (.r 0) x = x
    simp [polygonMove]
  mul_smul := by
    intro g h x
    change polygonMove (g*h) x = polygonMove g (polygonMove h x)
    cases g <;> cases h <;> simp [polygonMove] <;> ring

theorem dihedral_equivalent (s t : ZMod n → Bool) :
    Equivalent (DihedralGroup n) s t ↔
      ∃ (i : ZMod n) (b : Bool),
        (∀ x, (s (i+x) ^^ b) = t x) ∨ (∀ x, (s (-(i+x)) ^^ b) = t x) := by
  constructor
  · rintro ⟨⟨g,b⟩,h⟩
    cases g with
    | r i => exact ⟨i,b,Or.inl (congrFun h)⟩
    | sr i => exact ⟨i,b,Or.inr (congrFun h)⟩
  rintro ⟨i,b,h|h⟩
  · exact ⟨(.r i,b),funext h⟩
  exact ⟨(.sr i,b),funext h⟩

theorem dihedral12 (s t : ZMod 12 → Bool) :
    Equivalent (DihedralGroup 12) s t ↔
      ∀ {K : Type} [Fintype K] (r : K → ZMod 12), Function.Injective r →
        Even (Fintype.card K) → Fintype.card K ≤ 6 →
        bin (DihedralGroup 12) s r (fun _ => false) =
          bin (DihedralGroup 12) t r (fun _ => false) := by
  refine ⟨fun h _ _ a _ _ _ => h.all a _,fun h => equivalent_iff_small.mpr ?_⟩
  intro K _ a inj even bound
  apply h a inj even
  rw [DihedralGroup.card] at bound
  by_contra e
  have g : 2 ^ 7 ≤ (2 : ℕ)^Fintype.card K :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

assert_kernel_only dihedral_equivalent
assert_kernel_only dihedral12
end TetraStereo.Combinatorics.Universal.Mode.Action
