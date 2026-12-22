import TetraStereo.Gaussian.ShearDyadicHomogeneity
import TetraStereo.Gaussian.ShearDyadicRelative
import TetraStereo.Gaussian.HatGaussian

/-!
# Graviterra — arbitrary central coefficient fields on the Gaussian quotient

The coefficient field K need not be dyadic, or even comparable with the
ordinary field by inclusion. Each central field action extends faithfully
to K(X) with X the original shear. Every nonconstant rational function
has a full-rank difference from all observed or central operators, yet
admits an actual involution exchanging it with all but countably many
ordinary dyadic scalars. The exceptional set may depend on the function.

There is also an operator-valued polynomial theorem. Lower coefficients
may be arbitrary observed or central graphs and need not commute with
one another. Only the leading coefficient must be injective.
-/

noncomputable section
namespace Graviterra.Gaussian
open Function Hat Shear ScalarTerms ScalarTable Cardinal
open scoped Cardinal
variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {K : Type} [Field K]

theorem operator_polynomial {d : ℕ} (A : Fin (d+1) → AddMonoid.End (V I u hu))
    (coeff : ∀ i, (observed I u hu).has (ScalarTerms.graph (A i)) ∨
      Central (ambient (model I u hu)) (A i))
    (top : Injective (A (Fin.last d))) {z : RatFunc Dyadic.Field2}
    (hz : CubicFunction.Nonconstant z) :
    Bijective (∑ i, A i * (shearFunctions I u hu z) ^ i.val : AddMonoid.End (V I u hu)) := by
  have M := shearFunctions_experiment I u hu hz
  have inv := OrbitTest.invertible A M (fun i => OrbitTest.admissible M.old (coeff i)) top
  rw [CubicFunction.orbit_zero] at inv
  exact inv

omit [Module ℚ (V I u hu)] in
theorem central_polynomial (f : K →+* AddMonoid.End (V I u hu))
    (hf : ∀ a, Central (ambient (model I u hu)) (f a))
    (p : Polynomial K) (hp : p ≠ 0) :
    Bijective (p.eval₂ f (shear I u hu) : AddMonoid.End (V I u hu)) := by
  letI := scalars I u hu
  have M := experiment I u hu
  have inv := OrbitTest.bijective M f (fun a => OrbitTest.admissible M.old (.inr (hf a))) p hp
  simpa only [Cubic.orbit,pow_zero,pow_one] using inv

structure CentralExtension (f : K →+* AddMonoid.End (V I u hu))
    (ρ : RatFunc K →+* AddMonoid.End (V I u hu)) : Prop where
  faithful : Injective ρ
  generator : ρ RatFunc.X = shear I u hu
  constants : ∀ a, ρ (RatFunc.C a) = f a
  family : Family (ambient (model I u hu)) (fun z => ρ z)
  units : ∀ z, z ≠ 0 → Bijective (ρ z)
  fixed : ∀ {J : Type} [Fintype J] (P : Label (model I u hu) J),
    (∀ v ∈ hat P, shear I u hu ∘ v ∈ hat P) →
    ∀ z, z ≠ 0 → (fun v => ρ z ∘ v) '' hat P = hat P
  gap : ∀ z, CubicFunction.Nonconstant z → ∀ Y : V I u hu → V I u hu,
    (observed I u hu).has (ScalarTerms.graph Y) ∨ Central (ambient (model I u hu)) Y →
      Gap (ranked (model I u hu)) Y (ρ z)
  exchange : ∀ z, CubicFunction.Nonconstant z → ∃ bad : Set Dyadic.Field2,
    bad.Countable ∧ ∀ c ∉ bad, ∃ j, Interchange (observed I u hu) (ρ z) (action I u hu c) j

theorem over_every_central_field (f : K →+* AddMonoid.End (V I u hu))
    (hf : ∀ a, Central (ambient (model I u hu)) (f a)) :
    ∃ ρ : RatFunc K →+* AddMonoid.End (V I u hu), CentralExtension I u hu f ρ := by
  have M := experiment I u hu
  obtain ⟨ρ,rx,rc,F,gap⟩ := OrbitTest.over_center M f hf
    (by intro i; simp only [Cubic.orbit,OrbitTest.cubeTower,pow_zero,pow_one])
  simp only [Cubic.orbit,pow_zero,pow_one] at rx
  have c (a : K) : Central (ambient (model I u hu)) (ρ (RatFunc.C a)) := by
    rw [rc]
    exact hf a
  have x (i : ℕ) : ρ RatFunc.X ^ (3^i) = Cubic.orbit (shear I u hu) i := by
    rw [rx]
    rfl
  have keeps {J : Type} [Fintype J] (P : Set (J → V I u hu))
      (hp : (ambient (model I u hu)).alg.has P) (hx : ∀ v ∈ P, shear I u hu ∘ v ∈ P)
      (z : RatFunc K) : ∀ v ∈ P, ρ z ∘ v ∈ P := by
    refine OrbitTest.keep ρ F M.ranks hp ?_ ?_ z
    · obtain ⟨Q,rfl⟩ := hp
      exact fun a => matrix_preserve (gaussian_presented I u hu) (ρ (RatFunc.C a))
        (fun T => (c a).2 _ (has_graph _ T)) Q
    rw [rx]
    exact hx
  have old (z : RatFunc K) : Preserves (observed I u hu) (ρ z) := by
    intro J _ P hp
    exact keeps P (M.old hp) (keep_shear u hu (codes I) hp) z
  refine ⟨ρ,?_,rx,rc,F,fun _ => OrbitTest.field_bijective ρ,?_,gap,?_⟩
  · letI := space_nontrivial (model I u hu)
    obtain ⟨v,hv⟩ := exists_ne (0 : V I u hu)
    letI : Nontrivial (AddMonoid.End (V I u hu)) :=
      ⟨1,0,fun e => hv (DFunLike.congr_fun e v)⟩
    exact ρ.injective
  · intro J _ P hx z hz
    apply Set.Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact keeps _ ⟨P,rfl⟩ hx z v hv
    intro v hv
    refine ⟨_,keeps _ ⟨P,rfl⟩ hx z⁻¹ v hv,?_⟩
    funext i
    change (ρ z * ρ z⁻¹) (v i) = v i
    rw [← map_mul,mul_inv_cancel₀ hz,map_one]
    rfl
  intro z hz
  have N := OrbitTest.relative ρ F M (central_ordinary I u hu) c x old hz
  obtain ⟨bad,hb,result⟩ := direct N ℚ (ScalarGenerated.dense (data u hu (codes I)))
    (ScalarGenerated.lin (data u hu (codes I))) aleph0_lt_continuum (space_sum (model I u hu))
  refine ⟨bad,hb,?_⟩
  intro b h
  have sw := (result b h).2
  rw [CubicFunction.orbit_zero] at sw
  exact actual N.old (F.has z) (Dyadic.arithmetic (dyadic I u hu) b) sw

#print axioms operator_polynomial
#print axioms central_polynomial
#print axioms over_every_central_field

end Graviterra.Gaussian
end
