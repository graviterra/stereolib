import TetraStereo.Gaussian.ShearDyadicGaussian
import TetraStereo.Gaussian.ShearDyadicSetup
import TetraStereo.Gaussian.ScalarMaximal

/-!
# Graviterra — exchange and maximal separation for every nonconstant function

Fix a nonconstant rational function z over the entire ordinary dyadic field.
Its value at the shear differs by full rank from every observed total graph
and from every central arithmetic operator. For all but countably many
ordinary scalars it can be interchanged with that scalar by a rational linear
involution on the original quotient, keeping the observed diagram. The
countable exceptional set is allowed to depend on z.
-/

noncomputable section
namespace Graviterra.Gaussian
open Function Hat Shear ScalarTerms ScalarTable Cardinal
open scoped Cardinal

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {z : RatFunc Dyadic.Field2}

theorem shearFunctions_preserve (a : RatFunc Dyadic.Field2) :
    Preserves (observed I u hu) (shearFunctions I u hu a) := by
  intro K _ P hp
  exact shearFunctions_keep I u hu P ((experiment I u hu).old hp)
    (keep_shear u hu (codes I) hp) a

theorem shearFunctions_experiment (hz : CubicFunction.Nonconstant z) :
    Setup (ambient (model I u hu)) (observed I u hu) (fun c => action I u hu c) Cubic.q
      (CubicFunction.orbit (shearFunctions I u hu) z) := by
  refine CubicFunction.lifted (shearFunctions I u hu) (experiment I u hu)
    (shearFunctions_family I u hu) (shearFunctions_C I u hu) ?_
    (shearFunctions_preserve I u hu) z hz
  intro i
  rw [shearFunctions_X]
  rfl

variable {I} {Y : V I u hu → V I u hu}

theorem shearFunctions_observed_gap (hz : CubicFunction.Nonconstant z)
    (h : (observed I u hu).has (ScalarTerms.graph Y)) :
    Gap (ranked (model I u hu)) Y (shearFunctions I u hu z) := by
  have hh := (shearFunctions_experiment I u hu hz).old_gap h
  rw [CubicFunction.orbit_zero] at hh
  exact hh

omit [Module ℚ (V I u hu)] in
theorem shearFunctions_central_gap (hz : CubicFunction.Nonconstant z)
    (h : Central (ambient (model I u hu)) Y) :
    Gap (ranked (model I u hu)) Y (shearFunctions I u hu z) := by
  letI := scalars I u hu
  have hh := (shearFunctions_experiment I u hu hz).central_gap h
  rw [CubicFunction.orbit_zero] at hh
  exact hh

variable (I)

omit [Module ℚ (V I u hu)] in
theorem shearFunctions_central_iff :
    Central (ambient (model I u hu)) (shearFunctions I u hu z) ↔
      ∃ c, z = RatFunc.C c := by
  constructor
  · intro h
    by_contra ne
    have hz : CubicFunction.Nonconstant z := fun c e => ne ⟨c,e⟩
    have e := (shearFunctions_central_gap u hu hz h).distance
    rw [ScalarTable.dist_self] at e
    norm_num at e
  rintro ⟨c,rfl⟩
  rw [shearFunctions_C]
  exact ⟨Dyadic.arithmetic (dyadic I u hu) c,
    fun _ h => Dyadic.ordinary_central (dyadic I u hu) c h⟩

theorem shearFunctions_exchange (hz : CubicFunction.Nonconstant z) :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad, ∃ J,
      Interchange (observed I u hu) (shearFunctions I u hu z) (action I u hu c) J := by
  have M := shearFunctions_experiment I u hu hz
  obtain ⟨bad,hb,result⟩ := direct M ℚ (ScalarGenerated.dense (data u hu (codes I)))
    (ScalarGenerated.lin (data u hu (codes I))) aleph0_lt_continuum (space_sum (model I u hu))
  refine ⟨bad,hb,?_⟩
  intro c hc
  have sw := (result c hc).2
  rw [CubicFunction.orbit_zero] at sw
  exact actual M.old (shearFunctions_graph I u hu z) (Dyadic.arithmetic (dyadic I u hu) c) sw

#print axioms shearFunctions_preserve
#print axioms shearFunctions_experiment
#print axioms shearFunctions_observed_gap
#print axioms shearFunctions_central_gap
#print axioms shearFunctions_central_iff
#print axioms shearFunctions_exchange

end Graviterra.Gaussian
end
