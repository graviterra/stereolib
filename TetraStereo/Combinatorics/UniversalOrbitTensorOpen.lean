import TetraStereo.Combinatorics.UniversalOrbitTensorPentagonCover

/-!
# Countable certificates for open continuation sets

Only the space of right parameters needs a countable basis. There is
no continuity assumption in the prefix. This is an overlapping cover,
so a given prefix may participate in infinitely many rectangles.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set TopologicalSpace

theorem open_cover {X Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    (R : X → Y → Prop) (h : ∀ x, IsOpen {y | R x y}) :
    ∃ (T : Type) (_ : Countable T) (A : T → Set X) (B : T → Set Y),
      ∀ x y, (∃ t, x ∈ A t ∧ y ∈ B t) ↔ R x y := by
  refine ⟨↥(countableBasis Y),inferInstance,fun t => {x | t.val ⊆ {y | R x y}},
    Subtype.val,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,hy⟩
    exact ht hy
  intro hy
  obtain ⟨b,hb,m,s⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
    (show y ∈ {y | R x y} from hy) (h x)
  exact ⟨⟨b,hb⟩,s,m⟩

namespace Pentagon
open Hinge

theorem sep_cont (u : ℝ) : Continuous (sep u) := by
  have g : Continuous fun v : ℝ => hinge (u,v) :=
    continuous_hinge.comp (continuous_const.prodMk continuous_id)
  have h : Continuous spanSq := by unfold spanSq; fun_prop
  exact h.comp g

def strict (lo hi : ℚ) (neg : Bool) (u v : ℝ) :=
  (neg = true → v ∈ Ioo (-1:ℝ) 0) ∧ sep u v ∈ Ioo (lo:ℝ) hi

theorem strict_cover (lo hi : ℚ) (neg : Bool) :
    ∃ (T : Type) (_ : Countable T) (A B : T → Set ℝ),
      ∀ u v, (∃ t, u ∈ A t ∧ v ∈ B t) ↔ strict lo hi neg u v := by
  apply open_cover
  intro u
  have h : IsOpen {v | sep u v ∈ Ioo (lo:ℝ) hi} := isOpen_Ioo.preimage (sep_cont u)
  cases neg
  · simpa [strict] using h
  simpa only [strict,true_implies,setOf_and, setOf_mem_eq] using
    (isOpen_Ioo (a := (-1:ℝ)) (b := 0)).inter h

assert_kernel_only sep_cont
assert_kernel_only strict_cover
end Pentagon
assert_kernel_only open_cover
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
