import TetraStereo.Gaussian.HatArithmeticIdeals
import TetraStereo.Gaussian.ScalarOrdinary

/-!
# Graviterra — the ordinary dyadic field in the arithmetic residue field

Use the existing compatible-residue model of the dyadic integers and its
fraction field. Every nonzero ordinary scalar defines a central unit, so
reduction embeds the whole field. No coefficient-field choice is involved.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Function Filter
open Graviterra.Dyadic

variable {S : System} [Module ℚ (Space S)] (B : Graviterra.Dyadic.Alphabet S)

def ordinaryCenter : Field2 →+* Center S :=
  package S (ordinary B) fun a => ⟨arithmetic B a,fun _ => ordinary_central B a⟩

theorem ordinary_apply (a : Field2) (x : Space S) :
    (ordinaryCenter B a).val x = ordinary B a x := rfl

def ordinaryResidue [IsLocalRing (Center S)] : Field2 →+* IsLocalRing.ResidueField (Center S) :=
  (IsLocalRing.residue (Center S)).comp (ordinaryCenter B)

theorem ordinary_embedding [IsLocalRing (Center S)] : Injective (ordinaryResidue B) :=
  (ordinaryResidue B).injective

theorem ordinary_integral (x : Int2) :
    ordinaryCenter B (algebraMap Int2 Field2 x) = integers S (representatives B x) := by
  apply center_ext
  intro y
  rw [ordinary_apply,ordinary_base,integral_eq,integers_apply]

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

def gaussianAlphabet : Graviterra.Dyadic.Alphabet (Shear.gaussian I u hu) where
  depth := Shear.depth
  exponent i := AddMonoidHom.ext ((gaussian_dyadic I u hu).free i).killed
  good := regular_int _ (Shear.stageShear I u hu) (Shear.regular I u hu)

theorem gaussian_ordinary :
    let G := Shear.gaussian I u hu
    letI := rational G (gaussianAlphabet I u hu).good
    letI : IsLocalRing (Center G) := gaussian_local I u hu
    Injective (ordinaryResidue (gaussianAlphabet I u hu)) := by
  let G := Shear.gaussian I u hu
  letI := rational G (gaussianAlphabet I u hu).good
  letI : IsLocalRing (Center G) := gaussian_local I u hu
  exact ordinary_embedding _

#print axioms ordinaryCenter
#print axioms ordinary_integral
#print axioms ordinary_embedding
#print axioms gaussian_ordinary

end Graviterra.Hat.Arithmetic
