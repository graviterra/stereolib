import TetraStereo.Gaussian.ShearDyadicConcrete
import TetraStereo.Gaussian.ShearDyadicStable
import TetraStereo.Gaussian.ScalarGaussian
import TetraStereo.Gaussian.ScalarFullRank

/-!
# Graviterra — the tensor shear is transcendental over the ordinary dyadic field

On the original arithmetic quotient at the original scales, the evaluation
of every nonzero polynomial over the ordinary field is a bijection. Thus
the shear and the ordinary scalars generate a faithful rational-function
field. Its elements have arithmetic graphs. Distinct functions attain full
rank distance, and all nonzero functions fix every shear-stable label.
-/

noncomputable section
namespace Graviterra.Gaussian
open Function Polynomial Hat Shear ScalarTerms ScalarTable

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

theorem dyadic_regular : DyadicLift.Regular (dyadic I u hu) (stageShear I u hu) :=
  DyadicLift.regular_shear (I := I) (u := u) (hu := hu) (dyadic I u hu) rfl

theorem shear_polynomial (p : Dyadic.Field2[X]) (hp : p ≠ 0) :
    Bijective (p.eval₂ (Dyadic.ordinary (dyadic I u hu)) (shear I u hu) :
      AddMonoid.End (V I u hu)) :=
  DyadicLift.polynomial_bij _ _ (dyadic_regular I u hu) p hp

def shearFunctions : RatFunc Dyadic.Field2 →+* AddMonoid.End (V I u hu) :=
  DyadicLift.action _ _ (dyadic_regular I u hu)

theorem shearFunctions_X : shearFunctions I u hu RatFunc.X = shear I u hu :=
  DyadicLift.action_X _ _ (dyadic_regular I u hu)

theorem shearFunctions_C (a : Dyadic.Field2) :
    shearFunctions I u hu (RatFunc.C a) = action I u hu a :=
  DyadicLift.action_C _ _ (dyadic_regular I u hu) a

theorem shearFunctions_injective : Injective (shearFunctions I u hu) :=
  DyadicLift.action_injective _ _ (dyadic_regular I u hu)

theorem shearFunctions_bijective (z : RatFunc Dyadic.Field2) (hz : z ≠ 0) :
    Bijective (shearFunctions I u hu z) :=
  DyadicLift.action_bij _ _ (dyadic_regular I u hu) z hz

theorem shearFunctions_graph (z : RatFunc Dyadic.Field2) :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (shearFunctions I u hu z)) :=
  DyadicLift.action_graph _ _ (dyadic_regular I u hu) z

theorem shearFunctions_keep {J : Type} [Fintype J] (P : Set (J → V I u hu))
    (hp : (ambient (model I u hu)).alg.has P)
    (keep : ∀ x ∈ P, shear I u hu ∘ x ∈ P)
    (z : RatFunc Dyadic.Field2) : ∀ x ∈ P, shearFunctions I u hu z ∘ x ∈ P := by
  obtain ⟨Q,rfl⟩ := hp
  exact DyadicLift.action_keep _ _ (dyadic_regular I u hu) Q keep z

theorem shearFunctions_fixed {J : Type} [Fintype J] (P : Set (J → V I u hu))
    (hp : (ambient (model I u hu)).alg.has P)
    (keep : ∀ x ∈ P, shear I u hu ∘ x ∈ P)
    (z : RatFunc Dyadic.Field2) (hz : z ≠ 0) :
    (fun x => shearFunctions I u hu z ∘ x) '' P = P := by
  obtain ⟨Q,rfl⟩ := hp
  exact DyadicLift.action_fixed _ _ (dyadic_regular I u hu) Q keep z hz

private lemma commuting_values {D W : Type} [CommRing D] [AddCommGroup W]
    (f : D →+* AddMonoid.End W) (a b : D) (x : W) :
    f a (f b x) = f b (f a x) :=
  DFunLike.congr_fun ((Commute.all a b).map f).eq x

private lemma separated_values {D W : Type} [CommRing D] [AddCommGroup W]
    (f : D →+* AddMonoid.End W) (hf : ∀ d, d ≠ 0 → Bijective (f d))
    (a b : D) (ne : a ≠ b) (x : W) (e : f a x = f b x) : x = 0 := by
  apply (hf (a-b) (sub_ne_zero.mpr ne)).1
  rw [(f (a-b)).map_zero, _root_.map_sub]
  exact sub_eq_zero.mpr e

theorem shearFunctions_family :
    Family (ambient (model I u hu)) (fun z => shearFunctions I u hu z) where
  has := shearFunctions_graph I u hu
  commute := commuting_values (shearFunctions I u hu)
  sep := separated_values (shearFunctions I u hu) (shearFunctions_bijective I u hu)

theorem shearFunctions_gap {a b : RatFunc Dyadic.Field2} (ne : a ≠ b) :
    Gap (ranked (model I u hu)) (shearFunctions I u hu a) (shearFunctions I u hu b) := by
  refine full_gap (ranks _) (shearFunctions_graph I u hu a) (shearFunctions_graph I u hu b) ?_
  apply Set.Subset.antisymm
  · rintro v ⟨ha,hb⟩
    have e : shearFunctions I u hu a (v false) = v true := ha
    have h₀ := (shearFunctions_family I u hu).sep a b ne (v false) (e.trans
      (show shearFunctions I u hu b (v false) = v true from hb).symm)
    have h₁ : v true = 0 := e.symm.trans ((congrArg (shearFunctions I u hu a) h₀).trans
      (_root_.map_zero _))
    exact funext fun j => by cases j with | false => exact h₀ | true => exact h₁
  exact Set.singleton_subset_iff.mpr ⟨_root_.map_zero (shearFunctions I u hu a),
    _root_.map_zero (shearFunctions I u hu b)⟩

#print axioms dyadic_regular
#print axioms shear_polynomial
#print axioms shearFunctions_X
#print axioms shearFunctions_C
#print axioms shearFunctions_injective
#print axioms shearFunctions_bijective
#print axioms shearFunctions_graph
#print axioms shearFunctions_keep
#print axioms shearFunctions_fixed
#print axioms shearFunctions_family
#print axioms shearFunctions_gap

end Graviterra.Gaussian
end
