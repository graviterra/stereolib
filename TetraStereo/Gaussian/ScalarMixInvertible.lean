import TetraStereo.Gaussian.ScalarMixTripleAction

/-!
# Graviterra — inverting the three-component example

The extra factor on the second group of copies is identity plus
a projection. Its inverse subtracts half that projection.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Function Hat Shear
theorem scale_projection {W : Type} [AddCommGroup W] [Module ℚ W]
    (p : W →+ W) (pp : ∀ x, p (p x) = p x) :
    Bijective (fun x => x + p x) := by
  let g := fun y => y - (2:ℚ)⁻¹ • p y
  have a (x : W) : (2:ℚ)⁻¹ • (x+x) = x := by
    rw [← two_smul ℚ x,inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]
  have b (x : W) : (2:ℚ)⁻¹ • x + (2:ℚ)⁻¹ • x = x := (smul_add _ _ _).symm.trans (a x)
  have left : LeftInverse g (fun x => x + p x) := by
    intro x
    change x + p x - (2:ℚ)⁻¹ • p (x + p x) = x
    rw [map_add,pp,a,add_sub_cancel_right]
  have right : RightInverse g (fun x => x + p x) := by
    intro x
    change x - (2:ℚ)⁻¹ • p x + p (x - (2:ℚ)⁻¹ • p x) = x
    rw [map_sub,map_rat_smul,pp]
    have eq : p x - (2:ℚ)⁻¹ • p x = (2:ℚ)⁻¹ • p x :=
      sub_eq_iff_eq_add.mpr (b _).symm
    rw [eq,sub_add_cancel]
  exact ⟨left.injective,right.surjective⟩

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) (s t : Finset I)
  [Module ℚ (V I u hu)]

theorem triple_bijective : Bijective (tripleAction u hu s t) := by
  have e : ⇑(tripleAction u hu s t) =
      hybrid u hu (s ∪ t) ∘ (fun x => x + mask u hu t x) := by
    funext x
    rw [triple_apply,comp_apply,map_add,hybrid_on u hu Finset.subset_union_right]
  rw [e]
  exact (hybrid_bijective u hu (s ∪ t)).comp
    (scale_projection (mask u hu t) (mask_twice u hu t))

#print axioms scale_projection
#print axioms triple_bijective

end Graviterra.Gaussian.Cycle
end
