import TetraStereo.Combinatorics.UniversalMolClarTorusSampling

/-! # Two-sided perturbations on a rank factor

A Hermitian perturbation of the identity stays positive semidefinite
for sufficiently small coefficients of either sign. The reciprocal of
one plus the sum of absolute eigenvalues is an explicit choice.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open scoped Matrix ComplexOrder
variable {r : ℕ} {H : Square r}

theorem shifted (m : H.IsHermitian) (t : ℝ)
    (b : ∀ j, 0 ≤ 1 + t * m.eigenvalues j) : (1 + t • H).PosSemidef := by
  let U : Square r := m.eigenvectorUnitary
  let f : Fin r → ℂ := fun j => m.eigenvalues j
  have s : H = U * Matrix.diagonal f * Uᴴ := by
    rw [m.spectral_theorem,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
    rfl
  have unit : U * Uᴴ = 1 := m.eigenvectorUnitary.property.2
  have d : ((1 : Square r) + t • Matrix.diagonal f).PosSemidef := by
    rw [← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.diagonal_add]
    apply Matrix.PosSemidef.diagonal
    intro j
    change (0:ℂ) ≤ 1 + t • f j
    rw [Complex.real_smul]
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,f] using
      (Complex.zero_le_real.mpr (b j))
  have y := d.mul_mul_conjTranspose_same U
  rwa [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,
    Matrix.smul_mul,unit,← s] at y

theorem perturb (m : H.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ (1 + t • H).PosSemidef ∧ (1 + (-t) • H).PosSemidef := by
  let u := ∑ j, |m.eigenvalues j|
  have nn : 0 ≤ u := sum_nonneg fun _ _ => abs_nonneg _
  have pos : 0 < u+1 := by linarith
  let t := (u+1)⁻¹
  have a (j) : |t*m.eigenvalues j| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
    have le : |m.eigenvalues j| ≤ u := single_le_sum (f := fun k => |m.eigenvalues k|) (fun k _ => abs_nonneg _) (mem_univ j)
    linarith
  refine ⟨t,inv_pos.mpr pos,shifted m _ ?_,shifted m _ ?_⟩
  · intro j
    linarith [(abs_le.mp (a j)).1]
  · intro j
    rw [neg_mul]
    linarith [(abs_le.mp (a j)).2]

assert_kernel_only perturb
end
end TetraStereo.Clar.Torus
