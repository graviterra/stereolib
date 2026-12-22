import TetraStereo.Gaussian.HatArithmeticRecovery
import TetraStereo.Gaussian.HatArithmeticOrdinary
import TetraStereo.Gaussian.HatArithmeticDegree
import TetraStereo.Gaussian.HatArithmeticRational

/-!
# Graviterra — continuum transcendence in the arithmetic scalars

Use only central powers of two, indexed by binary streams. Their residues
are algebraically independent over the ordinary dyadic field. The
transcendence degree is exactly continuum, and the corresponding rational
function field embeds in the center itself with the prescribed generators.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Function Cardinal Graviterra.Dyadic Coding
open scoped Cardinal

variable {S : System}
  {N : ℕ → ℕ} (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  (B : Graviterra.Dyadic.Alphabet S) (hb : B.depth = N)

include hn hb in
lemma standard_ordinary (a : Int2) : standardPart S.U (representatives B a) = a := by
  refine Graviterra.Dyadic.ext fun m => (fixed_residue_iff S.U _ m (ev m a)).mpr ?_
  filter_upwards [hn.eventually (eventually_ge_atTop m)] with i hi
  rw [representatives,hb,Int.cast_natCast]
  exact lift_val hi a

variable [Module ℚ (Space S)] [IsLocalRing (Center S)]

include hb in
theorem residue_independent :
    letI := (ordinaryResidue B).toAlgebra
    AlgebraicIndependent Field2 (family (exactPrecision d hn)) := by
  letI := (ordinaryResidue B).toAlgebra
  apply independent (exactPrecision d hn) hn
  · intro p
    have hs : Slow S N (score p ∘ N) := (negligible p).comp hn
    rw [scaleWord,den_eq]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (denominator d hs)
  intro a
  refine ⟨representatives B a,standard_ordinary hn B hb a,?_⟩
  change IsLocalRing.residue (Center S) (integers S (representatives B a)) =
    IsLocalRing.residue (Center S) (ordinaryCenter B (algebraMap Int2 Field2 a))
  rw [ordinary_integral]

include d hn hb in
theorem continuum_degree :
    letI := (ordinaryResidue B).toAlgebra
    Algebra.trdeg Field2 (IsLocalRing.ResidueField (Center S)) = 𝔠 := by
  letI := (ordinaryResidue B).toAlgebra
  exact degree (exactPrecision d hn) (residue_independent d hn B hb)

def generators (S : System) [Module ℚ (Space S)] (N : ℕ → ℕ) (s : Stream) : Center S :=
  integers S (den (exponent s ∘ N))

include d hn hb in
theorem center_field :
    ∃ f : FractionRing (MvPolynomial Stream Field2) →+* Center S, Injective f ∧
      ∀ p, f (algebraMap (MvPolynomial Stream Field2) (FractionRing (MvPolynomial Stream Field2)) p)
        = MvPolynomial.eval₂Hom (ordinaryCenter B) (generators S N) p := by
  exact rational_field (ordinaryCenter B) (generators S N) (residue_independent d hn B hb)

theorem gaussian_continuum (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian I u hu
    letI := rational G (gaussianAlphabet I u hu).good
    letI : IsLocalRing (Center G) := gaussian_local I u hu
    letI := (ordinaryResidue (gaussianAlphabet I u hu)).toAlgebra
    Algebra.trdeg Field2 (IsLocalRing.ResidueField (Center G)) = 𝔠 := by
  let G := Shear.gaussian I u hu
  letI := rational G (gaussianAlphabet I u hu).good
  letI : IsLocalRing (Center G) := gaussian_local I u hu
  exact continuum_degree (gaussian_dyadic I u hu) (depth_diverges I u hu)
    (gaussianAlphabet I u hu) rfl

#print axioms residue_independent
#print axioms continuum_degree
#print axioms center_field
#print axioms gaussian_continuum

end Graviterra.Hat.Arithmetic
