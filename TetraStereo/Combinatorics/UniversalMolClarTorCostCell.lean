import TetraStereo.Combinatorics.UniversalMolClarTorusPure
import TetraStereo.Combinatorics.UniversalMolClarLoopWitness
import TetraStereo.Combinatorics.UniversalMolClarSpectral

/-! # The local response of the fifty-spin code

The code vectors are the P drawing and the normalized Q−R
residual. Probe their real and imaginary cross entries using
the previously computed circle moments.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

abbrev Probe := Quantum.Word Circle.Position

def cell (w : Probe) := pull localKet (matrix w)

theorem identity : cell (fun _ => one) = eye := by
  rw [cell,matrix_one]
  funext s t
  rw [pull,form_eye,eye]
  split
  next e =>
    subst t
    simp only [← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_sum,local_norm,
      Complex.ofReal_one]
  next n =>
    exact sum_eq_zero fun x _ => by rw [local_real,local_disjoint n]

theorem expansion (u : ℂ) (x : Circle.State) :
    Circle.psi u x = Circle.normalize *
      (localKet false x + (u * unitV⁻¹) * localKet true x) := by
  simp [Circle.psi,Circle.unscaled,localKet,mul_assoc,unitV_ne]

theorem response (u : ℂ) (w : Probe) :
    Circle.moment u w = (Complex.normSq Circle.normalize : ℂ) *
      (cell w false false + (u * unitV⁻¹) * cell w false true +
        (conj u * unitV⁻¹) * cell w true false +
        (conj u * unitV⁻¹) * (u * unitV⁻¹) * cell w true true) := by
  let f := fun x => localKet false x + (u * unitV⁻¹) * localKet true x
  have eq : Circle.ensemble u = scale Circle.normalize (vector f) :=
    funext fun x => funext fun _ => expansion u x
  have z : conj unitV = unitV := by simp [unitV]
  rw [Circle.moment,eq,read_scale,read_vector]
  unfold f
  rw [Circle.superpose,map_mul,map_inv₀,z]
  rfl

def prefactor := (Complex.normSq Circle.normalize : ℂ) * 2 * unitV⁻¹

theorem prefactor_ne : prefactor ≠ 0 := by
  unfold prefactor
  refine mul_ne_zero (mul_ne_zero ?_ (by norm_num)) (inv_ne_zero unitV_ne)
  rw [Circle.normalize_norm]
  norm_num

theorem real_response (w : Probe) :
    Circle.moment 1 w - Circle.moment (-1) w =
      prefactor * (cell w false true + cell w true false) := by
  rw [response,response,prefactor]
  simp only [map_one,map_neg]
  ring

theorem imaginary_response (w : Probe) :
    Circle.moment Complex.I w - Circle.moment (-Complex.I) w =
      (prefactor * Complex.I) * (cell w false true - cell w true false) := by
  rw [response,response,prefactor]
  simp only [Complex.conj_I,map_neg]
  ring

theorem symmetric_sum (w : Probe) (e : Circle.moment 1 w = Circle.moment (-1) w) :
    cell w false true + cell w true false = 0 :=
  (mul_eq_zero.mp ((real_response w).symm.trans (sub_eq_zero.mpr e))).resolve_left prefactor_ne

theorem skew_difference (w : Probe)
    (e : Circle.moment Complex.I w = Circle.moment (-Complex.I) w) :
    cell w false true = cell w true false :=
  sub_eq_zero.mp ((mul_eq_zero.mp ((imaginary_response w).symm.trans (sub_eq_zero.mpr e))).resolve_left
    (mul_ne_zero prefactor_ne Complex.I_ne_zero))

theorem real_cells (w : Probe) (a : ∀ j, w j ≠ Y) (s t : Bool) :
    cell w s t = cell w t s := by
  have b : occurs Y w = 0 := by simp [occurs,a]
  change form (localKet s) (localKet t) (matrix w) = form (localKet t) (localKet s) (matrix w)
  rw [Circle.form_reverse w (localKet t)]
  simp only [form,map_sum,map_mul,local_real,matrix_conj,b,pow_zero,one_mul]

assert_kernel_only identity
assert_kernel_only response
assert_kernel_only real_response
assert_kernel_only imaginary_response
assert_kernel_only real_cells
end
end TetraStereo.Clar.TorCost
