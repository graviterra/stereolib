import TetraStereo.Combinatorics.UniversalMolClarSixPureAggregate
import TetraStereo.Combinatorics.UniversalMolClarSixBonds

/-! # Physical matching coefficients and the doubled polynomial

All coefficients in this reduction multiply normalized bond vectors.
The common normalization of the intensity is therefore explicit.
-/
namespace TetraStereo.Clar.Six.Pure
open Finset Matching MvPolynomial Quantum Support Columns
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {r : ℕ} {A : Ens (Bits I) r} {a : Coeff E} {b : Fin r → Coeff E}

def Uses (A : Ens (Bits I) r) (b : Fin r → Coeff E) :=
  ∀ j, synthesize (b j) = ket A j

theorem Uses.wave (h : Uses A b) (j : Fin r) :
    amplitude A j = C (Dimer.d ^ Fintype.card I) * Matching.wave (b j) := by
  apply corners_ext (chart_thin _) (fun i => (degreeOf_C_mul_le ..).trans
    (Columns.thin (wave_in _) i))
  intro z
  have e := congrFun (amplitude_bits A j) z
  rw [←h,convert_synthesize,Pi.smul_apply,smul_eq_mul,←wave_eval] at e
  rw [map_mul,eval_C]
  exact e

omit [DecidableEq I] in
theorem scaled (p : Poly (Sites I)) :
    normSq (C (Dimer.d ^ Fintype.card I) * p) =
      C (((2:ℂ)⁻¹) ^ Fintype.card I) * normSq p := by
  have c : bar (C (Dimer.d^Fintype.card I) : Poly (Sites I)) =
      C (Dimer.d^Fintype.card I) := by simp [bar]
  rw [normSq,map_mul,c,←d_power,map_mul,normSq]
  ring

theorem Uses.expansion (h : Uses A b) : portrait A =
    C (((2:ℂ)⁻¹) ^ Fintype.card I) * ∑ j, Stripe.combination (coupling (b j)) := by
  simp only [portrait,Stripe.raw,intensity,h.wave,scaled,map_one,one_mul,
    ←Matching.expand,mul_sum]

theorem portrait_difference (h : Uses A b) :
    portrait (vector (synthesize a)) - portrait A =
      C (((2:ℂ)⁻¹) ^ Fintype.card I) * Stripe.combination (aggregate a b) := by
  have t : Uses (vector (synthesize a)) (fun _ => a) := fun _ => rfl
  rw [t.expansion,h.expansion,Fintype.sum_unique,←mul_sub]
  congr 1
  simp only [aggregate,Stripe.combination,map_sub,map_sum,sub_mul,sum_mul,sum_sub_distrib]
  conv_lhs => rhs; rw [sum_comm]

theorem square_norm (y : ℂ) : square y = (Complex.normSq y : ℂ) := by
  rw [square,Complex.normSq_eq_conj_mul_self,mul_comm]

omit [DecidableEq I] in
theorem balanced (c : Chart E) (h : Uses A b) (u : RealVec (synthesize a))
    (z : SameZ (vector (synthesize a)) A) : Balanced a b := by
  constructor
  · intro p
    obtain ⟨y,e⟩ := isolate_value c p
    have f := congrFun (convert_synthesize a) y
    rw [Pi.smul_apply,smul_eq_mul,e,convert_apply] at f
    apply mul_left_cancel₀ (pow_ne_zero (Fintype.card I) Dimer.d_ne)
    conv_rhs => rw [← f]
    unfold RealVec at u
    simpa only [map_mul,map_pow,Dimer.d_real,u,Bonds.sign_real] using
      (congrArg conj f.symm)
  intro p
  obtain ⟨y,e⟩ := isolate_value c p
  have f (t : Coeff E) :
      Complex.normSq (synthesize t (Bonds.flipped y)) =
        Complex.normSq (Dimer.d ^ Fintype.card I) * Complex.normSq (t p) := by
    rw [←convert_norm,convert_synthesize,Pi.smul_apply,smul_eq_mul,e,map_mul]
  have g : ∀ j x, A x j = synthesize (b j) x := fun j x => congrFun (h j).symm x
  have m := z (Bonds.flipped y)
  rw [row_mass,row_mass,Complex.ofReal_inj,Fintype.sum_unique] at m
  simp only [vector,g,f,←mul_sum] at m
  have r := mul_left_cancel₀
    (mt Complex.normSq_eq_zero.mp (pow_ne_zero (Fintype.card I) Dimer.d_ne)) m
  simp only [square_norm,←Complex.ofReal_sum,r]

assert_kernel_only portrait_difference
assert_kernel_only balanced
end
end TetraStereo.Clar.Six.Pure
