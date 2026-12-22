import TetraStereo.Gaussian.HatArithmeticContinuum
import TetraStereo.Gaussian.HatArithmeticCoefficient

/-!
# Graviterra — coefficient fields of the actual arithmetic center

Every maximal field in the center maps isomorphically to the recovered
residue field. One can choose a section preserving the prescribed ordinary
dyadic action and the entire independent family of scalar powers.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Function IsLocalRing Graviterra.Dyadic Coefficient Coding

variable {S : System} [Module ℚ (Space S)] [IsLocalRing (Center S)]
  {N : ℕ → ℕ} (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  (B : Graviterra.Dyadic.Alphabet S)

include B in
theorem residue_charZero : CharZero (ResidueField (Center S)) := by
  let f := (ordinaryResidue B).comp (algebraMap Int2 Field2)
  have hi : Injective f := (ordinary_embedding B).comp (IsFractionRing.injective Int2 Field2)
  exact ⟨fun m n h => Nat.cast_injective (hi (by rw [map_natCast,map_natCast]; exact h))⟩

include d hn B in
theorem coefficient_fields {A : Subring (Center S)} (ha : Maximal FieldIn A) :
    Bijective ((IsLocalRing.residue (Center S)).comp A.subtype) := by
  letI := residue_charZero B
  exact maximal_bijective (fun x => ((valuation d hn).residue_zero x).mp) ha

include d hn B in
theorem extend_field {A : Subring (Center S)} (ha : FieldIn A) :
    ∃ f : ResidueField (Center S) →+* Center S, RightInverse f (IsLocalRing.residue (Center S)) ∧
      ∀ a ∈ A, f (IsLocalRing.residue (Center S) a) = a := by
  letI := residue_charZero B
  exact section_extends (fun x => ((valuation d hn).residue_zero x).mp) ha

include d hn in
theorem prescribed (hb : B.depth = N) :
    ∃ f : ResidueField (Center S) →+* Center S, RightInverse f (IsLocalRing.residue (Center S)) ∧
      (∀ a : Field2, f (ordinaryResidue B a) = ordinaryCenter B a) ∧
      (∀ s : Stream, f (IsLocalRing.residue (Center S) (generators S N s)) = generators S N s) := by
  obtain ⟨g,_,hg⟩ := center_field d hn B hb
  obtain ⟨f,hf,he⟩ := extend_field d hn B (field_range g)
  refine ⟨f,hf,fun a => he (ordinaryCenter B a) ?_,fun s => he (generators S N s) ?_⟩
  · exact ⟨_,(hg (MvPolynomial.C a)).trans (MvPolynomial.eval₂Hom_C _ _ _)⟩
  exact ⟨_,(hg (MvPolynomial.X s)).trans (MvPolynomial.eval₂Hom_X' _ _ _)⟩

theorem gaussian_sections (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian I u hu
    let B := gaussianAlphabet I u hu
    letI := rational G B.good
    letI : IsLocalRing (Center G) := gaussian_local I u hu
    (∀ A : Subring (Center G), Maximal FieldIn A →
      Bijective ((IsLocalRing.residue (Center G)).comp A.subtype)) ∧
    ∃ f : ResidueField (Center G) →+* Center G, RightInverse f (IsLocalRing.residue (Center G)) ∧
      (∀ a : Field2, f (ordinaryResidue B a) = ordinaryCenter B a) ∧
      (∀ s : Stream, f (IsLocalRing.residue (Center G) (generators G Shear.depth s)) =
        generators G Shear.depth s) := by
  let G := Shear.gaussian I u hu
  let B := gaussianAlphabet I u hu
  letI := rational G B.good
  letI : IsLocalRing (Center G) := gaussian_local I u hu
  have d := gaussian_dyadic I u hu
  have h := depth_diverges I u hu
  exact ⟨fun _ ha => coefficient_fields d h B ha,prescribed d h B rfl⟩

#print axioms residue_charZero
#print axioms coefficient_fields
#print axioms extend_field
#print axioms prescribed
#print axioms gaussian_sections

end Graviterra.Hat.Arithmetic
