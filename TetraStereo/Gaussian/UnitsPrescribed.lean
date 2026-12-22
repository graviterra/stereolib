import TetraStereo.Gaussian.UnitsDepth
import TetraStereo.Gaussian.UnitsDomain
import TetraStereo.Gaussian.UnitsTensor

/-!
# Graviterra — prescribed scalar lift with sharp intersection

Use the actual field K as the algebraic extension of the field generated
by its chosen transcendence basis. Thus no separate algebraic closure or
extension of a basis matching to that closure is needed.
-/

noncomputable section
namespace Graviterra.UnitsPrescribed

open scoped TensorProduct
open UnitsTensor

variable {k K A R ι : Type*} [Field k] [Field K] [Algebra k K]
  [Ring A] [Nontrivial A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
  [CommRing R] {P : Subring A} {v : ι → K}

/-- Start from a relatively closed subfield, the rational action and
the polynomial test over ordinary coefficients. The action of full binary
multiplicity slots supplies the units. Tensor faithfulness follows internally. -/
theorem prescribed [CharZero k] (hc : UnitsRegular.Closed k K) (hv : IsTranscendenceBasis k v)
    (code : K ↪ (ℕ → Bool))
    (f : IntermediateField.adjoin k (Set.range v) →ₐ[k] A)
    (Q : UnitsDepth.QuotientAction R f.toRingHom P)
    (p : MvPolynomial ι K →ₐ[K] A)
    (hmatch : ∀ i, f ⟨v i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ = p (MvPolynomial.X i))
    (hp : ∀ q, q ≠ 0 → IsUnit (p q)) :
    ∃ g : K →ₐ[k] A, Function.Injective g ∧ (∀ x, g x ∈ P) ∧
      (∀ x : IntermediateField.adjoin k (Set.range v), g x.val = f x) ∧
      (∀ i, g (v i) = p (MvPolynomial.X i)) ∧
      Function.Injective (product K g) ∧
      (∀ z : K ⊗[k] K, z ≠ 0 → IsUnit (product K g z)) ∧
      Set.range (algebraMap K A) ∩ Set.range g = Set.range (algebraMap k A) := by
  haveI := UnitsRegular.square_domain hc
  obtain ⟨u, inj, old, inside⟩ :=
    UnitsDepth.lift Q code (fun x => (hv.isAlgebraic_field.1 x).isIntegral)
  let g : K →ₐ[k] A :=
    { u with commutes' := fun c => (old (algebraMap k _ c)).trans (f.commutes c) }
  have match' (i : ι) : g (v i) = p (MvPolynomial.X i) :=
    (old ⟨v i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩).trans (hmatch i)
  have faithful := tensor_injective g p hv match' hp
  exact ⟨g, inj, inside, old, match', faithful, fun _ hz => tensor_units g p hv match' hp hz,
    intersection g faithful⟩

#print axioms prescribed

end Graviterra.UnitsPrescribed
end
