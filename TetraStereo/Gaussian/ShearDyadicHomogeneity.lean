import TetraStereo.Gaussian.ShearDyadicExchange
import TetraStereo.Gaussian.ScalarRealization

/-!
# Graviterra — one orbit contains all nonconstant rational functions

For similarity by rational linear maps preserving the complete observed
diagram, the exceptional set inside the rational function field is countable
and consists entirely of constants. The conjugating maps between two
functions need not be involutions. For a nonconstant function and an
ordinary scalar admitting an interchange, the involution reverses centrality
and must change the arithmetic table.
-/

noncomputable section
namespace Graviterra.Gaussian
open Function Hat Shear ScalarTerms ScalarTable

section
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y Z : Space S →+ Space S}

def SameOldOrbit (D : Old (Space S)) (X Y : Space S →+ Space S) : Prop :=
  ∃ j : Space S ≃ₗ[ℚ] Space S, (∀ x, j (X x) = Y (j x)) ∧
    ∀ {K : Type} [Fintype K] {P : Set (K → Space S)}, D.has P →
      ∀ v, v ∈ P ↔ j ∘ v ∈ P

theorem SameOldOrbit.symm (h : SameOldOrbit D X Y) : SameOldOrbit D Y X := by
  obtain ⟨j,e,fix⟩ := h
  refine ⟨j.symm,?_,?_⟩
  · intro x
    apply j.injective
    rw [j.apply_symm_apply,e,j.apply_symm_apply]
  intro K _ P hp v
  have eq : j ∘ (j.symm ∘ v) = v := funext fun _ => j.apply_symm_apply _
  have a := (fix hp (j.symm ∘ v)).symm
  rwa [eq] at a

theorem SameOldOrbit.trans (h : SameOldOrbit D X Y) (h' : SameOldOrbit D Y Z) :
    SameOldOrbit D X Z := by
  obtain ⟨j,e,fix⟩ := h
  obtain ⟨k,f,keep⟩ := h'
  refine ⟨j.trans k,fun x => (congrArg k (e x)).trans (f (j x)),?_⟩
  exact fun {_} [_] {_} hp v => (fix hp v).trans (keep hp (j ∘ v))

theorem Interchange.orbit {j : Space S ≃ₗ[ℚ] Space S} (h : Interchange D X Y j) :
    SameOldOrbit D X Y := ⟨j,h.forward,h.fixed⟩

end

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {z : RatFunc Dyadic.Field2}

theorem shearFunctions_like_shear (hz : CubicFunction.Nonconstant z) :
    SameOldOrbit (observed I u hu) (shear I u hu) (shearFunctions I u hu z) := by
  obtain ⟨A,ha,fa⟩ := witnesses u hu (codes I)
  obtain ⟨B,hb,fb⟩ := shearFunctions_exchange I u hu hz
  obtain ⟨c,hc⟩ := Dyadic.outside (ha.union hb)
  obtain ⟨j,hj⟩ := fa c (fun e => hc (.inl e))
  obtain ⟨k,hk⟩ := fb c (fun e => hc (.inr e))
  exact hj.toInterchange.orbit.trans hk.orbit.symm

theorem shearFunctions_homogeneous :
    ∃ bad : Set (RatFunc Dyadic.Field2), bad.Countable ∧
      (∀ z ∈ bad, ∃ c, z = RatFunc.C c) ∧
      (∀ z, z ∉ bad ↔
        SameOldOrbit (observed I u hu) (shear I u hu) (shearFunctions I u hu z)) ∧
      ∀ a ∉ bad, ∀ b ∉ bad, SameOldOrbit (observed I u hu)
        (shearFunctions I u hu a) (shearFunctions I u hu b) := by
  let bad := {z | ¬ SameOldOrbit (observed I u hu) (shear I u hu) (shearFunctions I u hu z)}
  have constant (a) (h : a ∈ bad) : ∃ c, a = RatFunc.C c := by
    by_contra ne
    exact h (shearFunctions_like_shear I u hu (fun c e => ne ⟨c,e⟩))
  have good (a) : a ∉ bad ↔
      SameOldOrbit (observed I u hu) (shear I u hu) (shearFunctions I u hu a) := not_not
  refine ⟨bad,?_,constant,good,fun a ha b hb =>
    ((good a).mp ha).symm.trans ((good b).mp hb)⟩
  obtain ⟨A,hA,h⟩ := witnesses u hu (codes I)
  apply (hA.image RatFunc.C).mono
  intro a ha
  obtain ⟨c,rfl⟩ := constant a ha
  refine ⟨c,?_,rfl⟩
  by_contra no
  obtain ⟨j,hj⟩ := h c no
  apply ha
  rw [shearFunctions_C]
  exact hj.toInterchange.orbit

theorem shearFunctions_reversal (hz : CubicFunction.Nonconstant z)
    {c : Dyadic.Field2} {j : V I u hu ≃ₗ[ℚ] V I u hu}
    (h : Interchange (observed I u hu) (shearFunctions I u hu z) (action I u hu c) j) :
    centerAt j (shearFunctions I u hu z) ∧ ¬ centerAt j (action I u hu c) ∧
      ¬ ∀ T ∈ arithmeticOperators I u hu, j ∘ T ∘ j.symm ∈ arithmeticOperators I u hu := by
  have noncentral : ¬ Central (ambient (model I u hu)) (shearFunctions I u hu z) := by
    intro e
    obtain ⟨b,hb⟩ := (shearFunctions_central_iff I u hu).mp e
    exact hz b hb
  have ordinary := central_ordinary I u hu c
  have hidden := (centerAt_iff j h.forward).mpr ordinary
  refine ⟨hidden,fun e => noncentral ((centerAt_iff j h.backward).mp e),?_⟩
  intro moves
  apply noncentral
  refine ⟨shearFunctions_graph I u hu z,?_⟩
  intro T ht x
  exact hidden.2 T ((presented_iff j T).mpr (moves T ht)) x

#print axioms SameOldOrbit.symm
#print axioms SameOldOrbit.trans
#print axioms shearFunctions_like_shear
#print axioms shearFunctions_homogeneous
#print axioms shearFunctions_reversal

end Graviterra.Gaussian
end
