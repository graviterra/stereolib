import TetraStereo.Combinatorics.UniversalMolClarSixQuad

/-! # Exact interference polynomial for the two real-column ensembles -/
namespace TetraStereo.Clar.Six.Quad
open Finset Equiv MvPolynomial Quantum
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I]

def prefactor (I : Type*) [Fintype I] := Dimer.d ^ Fintype.card I * (2:ℂ)⁻¹

theorem prefactor_real (I : Type*) [Fintype I] :
    bar (C (prefactor I) : Poly (Sites I)) = C (prefactor I) := by
  simp [bar,prefactor,map_ofNat]

theorem prefactor_square (I : Type*) [Fintype I] :
    4 * (C (prefactor I) : Poly (Sites I)) ^ 2 = C (((2:ℂ)⁻¹)^Fintype.card I) := by
  rw [←map_pow,←map_ofNat C 4,←map_mul,←d_power]
  congr 1
  unfold prefactor
  ring

theorem stored_bond (p : Perm I) (x : Bits I) :
    Bonds.signed x * Bonds.bond p (Bonds.flipped x) =
      Dimer.d ^ Fintype.card I * eval (pt x) (dimer p) := by
  rw [Bonds.encoded,Support.sign_flip,Support.flipped_twice,eval_dimer,←mul_assoc,
    mul_left_comm (Bonds.signed x) (Dimer.d^_),Support.sign_cancel,mul_one]

variable [DecidableEq I]

theorem plus (D : Quad I) : amplitude D.linked 0 =
    C (prefactor I) * (dimer D.p + dimer D.q) := by
  apply corners_ext (chart_thin _) (fun i => (degreeOf_C_mul_le ..).trans
    ((degreeOf_add_le ..).trans (max_le (thin_dimer _ i) (thin_dimer _ i))))
  intro z
  have k := congrFun (amplitude_bits D.linked 0) z
  rw [amplitude,Matching.outcomes,Support.convert_apply,ket,linked,Matrix.cons_val_zero] at k
  rw [k,map_mul,eval_C,map_add,mul_left_comm _ (2:ℂ)⁻¹,mul_add (Bonds.signed z),
    stored_bond,stored_bond,prefactor]
  ring

theorem minus (D : Quad I) : amplitude D.linked 1 =
    C (prefactor I) * (dimer D.r - dimer D.s) := by
  apply corners_ext (chart_thin _) (fun i => (degreeOf_C_mul_le ..).trans
    ((degreeOf_sub_le ..).trans (max_le (thin_dimer _ i) (thin_dimer _ i))))
  intro z
  have k := congrFun (amplitude_bits D.linked 1) z
  rw [amplitude,Matching.outcomes,Support.convert_apply,ket,linked,Matrix.cons_val_one,Matrix.cons_val_zero] at k
  rw [k,map_mul,eval_C,map_sub,mul_left_comm _ (2:ℂ)⁻¹,mul_sub (Bonds.signed z),
    stored_bond,stored_bond,prefactor]
  ring

theorem quadratic (D : Quad I) : portrait D.linked =
    C (prefactor I)^2 * ((dimer D.p + dimer D.q)^2 + (dimer D.r - dimer D.s)^2) := by
  simp only [portrait,Stripe.raw,Columns.intensity,Fin.sum_univ_two,map_one,one_mul,plus,minus,
    normSq,map_add,map_sub,map_mul,prefactor_real,bar_dimer]
  ring

def contrast (D : Quad I) := dimer D.p * dimer D.q - dimer D.r * dimer D.s

theorem interference (D : Quad I) : portrait D.linked - portrait D.swap.linked =
    C (((2:ℂ)⁻¹)^Fintype.card I) * D.contrast := by
  rw [quadratic,quadratic,contrast,swap]
  linear_combination (dimer D.p * dimer D.q - dimer D.r * dimer D.s) * prefactor_square I

assert_kernel_only interference
end
end TetraStereo.Clar.Six.Quad
