import TetraStereo.Gaussian.ProbeCode
import TetraStereo.Gaussian.ProbeBase
import TetraStereo.Gaussian.ProbeTensor
import TetraStereo.Gaussian.ShearDyadicGaussian
import TetraStereo.Gaussian.ScalarResolvent

/-!
# Graviterra — one explicit subspace for the original Gaussian shear

The same arithmetic graph works independently of the coefficients.
It detects all rational functions of the shear over the ordinary
dyadic field, and its restriction detects precisely the projective
classes over ℚ. The abstract version only uses centrality of constants,
arithmetic graphs of values, and the value of the indeterminate.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Function Gaussian

theorem Code.restrict {K L : Type} [Field K] [Field L] {S : System}
    {ρ : RatFunc L →+* AddMonoid.End (Space S)} {X : Set (Space S)}
    (c : Code ρ X) (f : K →+* L) : Code (ρ.comp (base f)) X := by
  refine ⟨fun _ => c.labels _,c.named,c.half,?_,?_⟩
  · intro a b ha hb h
    exact c.equal (IsUnit.map (base f) ha.isUnit).ne_zero
      (IsUnit.map (base f) hb.isUnit).ne_zero ((base_same f a b).mpr h)
  intro a b ha hb h
  exact c.apart (IsUnit.map (base f) ha.isUnit).ne_zero
    (IsUnit.map (base f) hb.isUnit).ne_zero (mt (base_same f a b).mp h)

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

def sensor : Set (V I u hu) := window (project I u hu) (transfer I u hu)

def sensorLabel : Label (model I u hu) Unit :=
  zeroSet _ (1 - projectStage I u hu - transferStage I u hu)

theorem sensor_label : un (sensorLabel I u hu) = sensor I u hu :=
  window_label (model I u hu) (projectStage I u hu) (transferStage I u hu)

theorem sensor_graph :
    sensor I u hu = (fun x => x + transfer I u hu x) '' {x | project I u hu x = x} :=
  (tensor_split I u hu).graph

variable {K : Type} [Field K]

theorem cubic_data (ρ : RatFunc K →+* AddMonoid.End (V I u hu))
    (hx : ρ RatFunc.X = Shear.shear I u hu)
    (hc : ∀ a, ScalarTable.Central (ambient (model I u hu)) (ρ (RatFunc.C a))) :
    Cubic (project I u hu) (transfer I u hu) ρ := by
  refine ⟨tensor_split I u hu,fun a => ?_,fun a => ?_,?_,?_⟩
  · exact AddMonoidHom.ext fun x => ((hc a).2 _ (has_graph _ (projectStage I u hu)) x).symm
  · exact AddMonoidHom.ext fun x => ((hc a).2 _ (has_graph _ (transferStage I u hu)) x).symm
  · rw [hx]
    exact project_shear I u hu
  rw [hx]
  exact transfer_shear I u hu

theorem central_code (ρ : RatFunc K →+* AddMonoid.End (V I u hu))
    (hx : ρ RatFunc.X = Shear.shear I u hu)
    (hc : ∀ a, ScalarTable.Central (ambient (model I u hu)) (ρ (RatFunc.C a)))
    (hg : ∀ z, Labeled (ρ z)) : Code ρ (sensor I u hu) :=
  encode (cubic_data I u hu ρ hx hc) hg ⟨sensorLabel I u hu,sensor_label I u hu⟩

theorem dyadic_code : Code (shearFunctions I u hu) (sensor I u hu) := by
  refine central_code I u hu _ (shearFunctions_X I u hu) ?_ (shearFunctions_graph I u hu)
  intro c
  rw [shearFunctions_C]
  exact ⟨Dyadic.arithmetic (dyadic I u hu) c,
    fun _ h => Dyadic.ordinary_central (dyadic I u hu) c h⟩

def rationalFunctions : RatFunc ℚ →+* AddMonoid.End (V I u hu) :=
  (shearFunctions I u hu).comp rationalBase

theorem rational_X : rationalFunctions I u hu RatFunc.X = Shear.shear I u hu := by
  change shearFunctions I u hu (base (algebraMap ℚ Dyadic.Field2) RatFunc.X) = _
  rw [base_X,shearFunctions_X]

theorem rational_C (q : ℚ) : rationalFunctions I u hu (RatFunc.C q) =
    action I u hu (algebraMap ℚ Dyadic.Field2 q) := by
  change shearFunctions I u hu (base (algebraMap ℚ Dyadic.Field2) (RatFunc.C q)) = _
  rw [base_C,shearFunctions_C]

lemma rational_value {W : Type} [AddCommGroup W] [Module ℚ W]
    (f : ℚ →+* AddMonoid.End W) (q : ℚ) (x : W) : f q x = q • x := by
  have e := congrArg f (Rat.den_mul_eq_num q)
  rw [map_mul,map_natCast,map_intCast] at e
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply smul_right_injective _ hd
  change (q.den : ℚ) • f q x = (q.den : ℚ) • q • x
  rw [← mul_smul,Rat.den_mul_eq_num,Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul]
  exact DFunLike.congr_fun e x

theorem rational_scalar [Module ℚ (V I u hu)] (q : ℚ) (x : V I u hu) :
    rationalFunctions I u hu (RatFunc.C q) x = q • x :=
  rational_value ((rationalFunctions I u hu).comp RatFunc.C) q x

theorem rational_code : Code (rationalFunctions I u hu) (sensor I u hu) :=
  (dyadic_code I u hu).restrict (algebraMap ℚ Dyadic.Field2)

theorem gaussian_probe :
    Hat.Single (sensor I u hu) ∧ weight (sensor I u hu) = 1/2 ∧
    Code (shearFunctions I u hu) (sensor I u hu) ∧
    Code (rationalFunctions I u hu) (sensor I u hu) :=
  ⟨(dyadic_code I u hu).named,(dyadic_code I u hu).half,dyadic_code I u hu,rational_code I u hu⟩

#print axioms Code.restrict
#print axioms sensor_label
#print axioms sensor_graph
#print axioms cubic_data
#print axioms central_code
#print axioms dyadic_code
#print axioms rational_X
#print axioms rational_C
#print axioms rational_scalar
#print axioms rational_code
#print axioms gaussian_probe

end Graviterra.Probe
