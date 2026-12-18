import TetraStereo.Combinatorics.UniversalMolClarXYZAltitude
import TetraStereo.Combinatorics.UniversalMolClarPlaneWitness
import TetraStereo.Combinatorics.UniversalMolClarSamplingCopies

/-! # The opposing relative phases as physical pure states -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Quantum Product
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}
def wave (P Q : Drawing E) (t : Bool) :=
  Quantum.scale Dimer.d (encode (code E) (Plane.combo P Q (if t then Complex.I else -Complex.I)))

theorem expected (P Q : Drawing E) (t : Bool) (O : Obs (Bits I)) :
    Quantum.read (wave P Q t) O =
    (pull (code E) O P P + pull (code E) O Q Q +
      (if t then Complex.I else -Complex.I) * (pull (code E) O P Q - pull (code E) O Q P)) / 2 := by
  rw [wave,read_scale,compress,Plane.eval_combo,Complex.normSq_eq_conj_mul_self,
    Dimer.d_real,Dimer.d_sq]
  cases t <;> simp only [ite_true,Bool.false_eq_true,ite_false,map_neg,Complex.conj_I,
    neg_neg,neg_mul,mul_neg,Complex.I_mul_I] <;> ring

theorem normalized_wave (P Q : Drawing E) (t : Bool) : Quantum.read (wave P Q t) eye = 1 := by
  rw [expected,Plane.real_eye P Q]
  simp [pull,code,Bonds.bond_norm]

theorem supported_wave (P Q : Drawing E) (t : Bool) : Support.Drawn E (wave P Q t) :=
  encode_iff.mpr ⟨_,encode_scale _ _ _⟩

def law (c : Chart E) (P Q : Drawing E) (t : Bool) := frequency c (wave P Q t)

theorem proper (c : Chart E) (P Q : Drawing E) (t : Bool) : Sampling.Law (law c P Q t) :=
  Sampling.physical c (normalized_wave P Q t)

theorem intensity (c : Chart E) (P Q : Drawing E) (t : Bool) (z : Bits I) :
    law c P Q t z = ((size c P z)^2 + (size c Q z)^2) / 2 +
      (if t then -(interference c P Q z).im else (interference c P Q z).im) := by
  have l := congrArg Complex.re (expected P Q t (projection c z))
  rw [Protocol.frequency_eq] at l
  have m (R T : Drawing E) : pull (code E) (projection c z) R T = interference c R T z :=
    form_effect _ _ _
  have k (R : Drawing E) : interference c R R z = ((size c R z)^2 : ℝ) := by
    rw [interference,size,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  simp only [m,k,←star c P Q z,Complex.ofReal_re] at l
  change Protocol.frequency (scheme c) (wave P Q t) z = _
  rw [l]
  cases t <;> simp [div_eq_mul_inv,Complex.mul_re,-Complex.ofReal_pow] <;> ring

assert_kernel_only normalized_wave
assert_kernel_only supported_wave
assert_kernel_only intensity
end
end TetraStereo.Clar.XYZ
