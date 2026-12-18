import TetraStereo.Combinatorics.UniversalMolClarLoopStarCriterion

/-! # The common mass and the two ordinary overlap counts

The scale of the phase signal requires only the number of binary
colorings compatible with each pair of matchings.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q R : Perm I} {u : ℂ}

def count (P Q : Perm I) := (univ.filter fun x => accepts P x ∧ accepts Q x).card

theorem overlap_sum (P Q : Perm I) :
    overlap P Q = (∑ x, if accepts P x ∧ accepts Q x then (1:ℝ) else 0) / 2^Fintype.card I := by
  rw [overlap,sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases p : accepts P x
  · by_cases q : accepts Q x
    · rw [if_pos q,if_pos ⟨p,q⟩,bond_of p,map_mul,sign_sq,mul_one,d,map_pow,Circle.d_norm,
        inv_pow,one_div]
    simp [q]
  simp [p,bond_off p]

theorem overlap_count (P Q : Perm I) :
    overlap P Q = (count P Q : ℝ) / 2^Fintype.card I := by
  rw [overlap_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem overlap_swap (P Q : Perm I) : overlap P Q = overlap Q P := by
  simp only [overlap_sum,and_comm]

theorem Coincident.mass_formula (h : Coincident P Q R) :
    mass P Q R = 3 - 2 * overlap Q R := by
  apply Complex.ofReal_injective
  rw [mass,← read_energy,read_vector]
  unfold raw
  rw [Circle.superpose,bond_norm]
  have pq : form (Bonds.bond P) (residual Q R) eye = 0 := by
    simp only [form,residual,mul_sub,sub_mul,sum_sub_distrib]
    change form (Bonds.bond P) (Bonds.bond Q) eye - form (Bonds.bond P) (Bonds.bond R) eye = 0
    rw [overlap_form,overlap_form,h.overlap_eq,sub_self]
  have qp : form (residual Q R) (Bonds.bond P) eye = 0 := by
    simp only [form,residual,map_sub,sub_mul,sum_sub_distrib]
    change form (Bonds.bond Q) (Bonds.bond P) eye - form (Bonds.bond R) (Bonds.bond P) eye = 0
    rw [overlap_form,overlap_form,overlap_swap Q P,overlap_swap R P,h.overlap_eq,sub_self]
  have rr : form (residual Q R) (residual Q R) eye =
      (1 - (overlap R Q : ℂ)) - ((overlap Q R : ℂ) - 1) := by
    simp only [form,residual,map_sub,mul_sub,sub_mul,sum_sub_distrib]
    change (form (Bonds.bond Q) (Bonds.bond Q) eye - form (Bonds.bond R) (Bonds.bond Q) eye) -
      (form (Bonds.bond Q) (Bonds.bond R) eye - form (Bonds.bond R) (Bonds.bond R) eye) = _
    rw [bond_norm,bond_norm,overlap_form,overlap_form]
  rw [pq,qp,rr,overlap_swap R Q,map_one,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_ofNat]
  ring

theorem Coincident.total_eq (h : Coincident P Q R) (hu : u * conj u = 1) :
    total P Q R u = mass P Q R := by
  simp only [total,h.raw_eq hu (show (1:ℂ)*conj 1 = 1 by simp),mass,energy,
    Fintype.sum_unique,vector]

theorem Coincident.born (h : Coincident P Q R) (hu : u * conj u = 1) (x : Bits I) :
    Complex.normSq (prep P Q R u x 0) = law P Q R u x := by
  rw [law,h.total_eq hu,prep,scale,vector,map_mul,normal_sq,div_eq_inv_mul]

theorem Coincident.slope_formula (h : Coincident P Q R) :
    slope P Q R = 4 * (count P Q : ℝ) /
      (3 * 2^Fintype.card I - 2 * (count Q R : ℝ)) := by
  rw [slope,h.mass_formula,overlap_count,overlap_count,← mul_div_assoc,← mul_div_assoc,
    div_div,mul_sub,mul_comm _ (3:ℝ),mul_div_cancel₀ _ (by positivity : (2:ℝ)^Fintype.card I ≠ 0)]

assert_kernel_only overlap_count
assert_kernel_only Coincident.mass_formula
assert_kernel_only Coincident.born
assert_kernel_only Coincident.slope_formula
end
end TetraStereo.Clar.Star
