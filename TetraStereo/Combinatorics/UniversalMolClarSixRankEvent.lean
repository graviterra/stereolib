import TetraStereo.Combinatorics.UniversalMolClarSixRankCounting

/-! # A polynomial model for arbitrary local complex product events
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Frame MvPolynomial
abbrev Coord (H : Type*) := H × Bool × Bool

variable {H : Type*} {S : Finset ℂ}

def raw (z : Coord H → ℝ) : Rows H :=
  fun i b => z (i,b,false) + Complex.I * z (i,b,true)

def encode (w : Rows H) : Coord H → ℝ :=
  fun p => if p.2.2 then (w p.1 p.2.1).im else (w p.1 p.2.1).re

theorem decode_raw (w : Rows H) : raw (encode w) = w := by
  funext i b
  simp [raw,encode,mul_comm Complex.I]

theorem raw_continuous : Continuous (raw (H := H)) := by
  unfold raw
  fun_prop

def Defined (S : Finset ℂ) (x : Curve.Vector H) : Prop :=
  ∀ v, x v ∈ rational S ∧ conj (x v) ∈ rational S

variable [Fintype H] {x : Curve.Vector H}

def amplitude (c : rational S) (p : Curve.Word H → rational S) :
    MvPolynomial (Coord H) (rational S) :=
  ∑ v, (∏ i, (X (i,v i,false) + C c * X (i,v i,true))) * C (p v)

theorem amplitude_eval (c : rational S) (p : Curve.Word H → rational S)
    (z : Coord H → ℝ) :
    aeval (asComplex z) (amplitude c p) =
      response H (fun v => (p v : ℂ)) (fun i b => z (i,b,false) + (c : ℂ) * z (i,b,true)) := by
  simp only [amplitude,map_sum,map_mul,map_prod,map_add,aeval_X,aeval_C,response_at]
  rfl

def intensity (c : Complex.I ∈ S) (a : Defined S x) :
    MvPolynomial (Coord H) (rational S) :=
  let t : rational S := ⟨_,algebra_gen c⟩
  amplitude t (fun v => ⟨x v,(a v).1⟩) *
    amplitude (-t) (fun v => ⟨conj (x v),(a v).2⟩)

theorem intensity_eval (c : Complex.I ∈ S) (a : Defined S x) (z : Coord H → ℝ) :
    aeval (asComplex z) (intensity c a) = (event (raw z) x : ℂ) := by
  rw [event,Complex.normSq_eq_conj_mul_self,mul_comm]
  simp only [intensity,map_mul,amplitude_eval,response_at,raw,map_sum,map_prod,map_add,
    Complex.conj_ofReal,Complex.conj_I]
  rfl

assert_kernel_only intensity_eval
end
end TetraStereo.Clar.Six.Rank
