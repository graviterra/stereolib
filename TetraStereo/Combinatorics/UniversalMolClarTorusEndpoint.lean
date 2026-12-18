import TetraStereo.Combinatorics.UniversalMolClarTorusNecessary

/-! # An explicit lower-rank endpoint of a diagonal-preserving perturbation

A nonzero Hermitian perturbation with zero sampled diagonal is
indefinite on a minimal rank factor. Moving from the identity until
the least eigenvalue vanishes gives the first boundary point.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open scoped Matrix ComplexOrder
variable {h r : ℕ} {X : Rows h r} {H : Square r} {w : Label h → ℂ}

theorem shift_rank (m : H.IsHermitian) (t : ℝ) {j : Fin r}
    (z : 1 + t * m.eigenvalues j = 0) : (1 + t • H).rank < r := by
  let U : Square r := m.eigenvectorUnitary
  let f : Fin r → ℂ := fun k => m.eigenvalues k
  have s : H = U * Matrix.diagonal f * Uᴴ := by
    rw [m.spectral_theorem,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
    rfl
  have unit : U * Uᴴ = 1 := m.eigenvectorUnitary.property.2
  have e : 1 + t • H = U * ((1 : Square r) + t • Matrix.diagonal f) * Uᴴ := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,unit,← s]
  rw [e]
  refine lt_of_le_of_lt ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)) ?_
  rw [← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.diagonal_add,Matrix.rank_diagonal]
  conv_rhs => rw [← Fintype.card_fin r]
  apply Fintype.card_subtype_lt (x := j)
  exact not_not.mpr (by
    simpa only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_one,Complex.ofReal_zero,f] using congrArg Complex.ofReal z)

theorem indefinite (k : X.rank = r) (z : sample X H = 0) (n : H ≠ 0) :
    ¬H.PosSemidef := by
  intro p
  have t : (X * H * Xᴴ).trace = 0 :=
    sum_eq_zero (fun s _ => congrFun z s)
  have y := (p.mul_mul_conjTranspose_same X).trace_eq_zero_iff.mp t
  obtain ⟨Y,e⟩ := left_inverse k
  apply n
  rw [← recover_square e H,y,Matrix.mul_zero,Matrix.zero_mul]

theorem endpoint (a : H.IsHermitian) (n : ¬H.PosSemidef) :
    ∃ t : ℝ, 0 < t ∧ (1 + t • H).PosSemidef ∧ (1 + t • H).rank < r := by
  have e : ¬(∀ i, 0 ≤ a.eigenvalues i) := fun m =>
    n (a.posSemidef_iff_eigenvalues_nonneg.mpr m)
  push Not at e
  obtain ⟨i,p⟩ := e
  obtain ⟨j,_,b⟩ := univ.exists_min_image a.eigenvalues ⟨i,mem_univ _⟩
  have q := (b i (mem_univ _)).trans_lt p
  let t := (-a.eigenvalues j)⁻¹
  have pos : 0 < t := inv_pos.mpr (neg_pos.mpr q)
  have z : 1 + t * a.eigenvalues j = 0 := by
    rw [show t = -((a.eigenvalues j)⁻¹) from inv_neg,neg_mul,
      inv_mul_cancel₀ q.ne,add_neg_cancel]
  refine ⟨t,pos,shifted a t ?_,shift_rank a t z⟩
  intro k
  exact z.symm.le.trans (add_le_add_right (mul_le_mul_of_nonneg_left (b k (mem_univ _)) pos.le) 1)

theorem reduced (m : X * Xᴴ ∈ body w) (k : X.rank = r)
    (a : H.IsHermitian) (z : sample X H = 0) (n : H ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ X * Xᴴ + t • (X * H * Xᴴ) ∈ body w ∧
      (X * Xᴴ + t • (X * H * Xᴴ)).rank < r := by
  obtain ⟨t,p,q,b⟩ := endpoint a (indefinite k z n)
  have e : X * (1 + t • H) * Xᴴ = X * Xᴴ + t • (X * H * Xᴴ) := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul]
  refine ⟨t,p,⟨e ▸ q.mul_mul_conjTranspose_same X,?_⟩,?_⟩
  · intro s
    rw [Matrix.add_apply,Matrix.smul_apply,m.2,← sample_apply,z,Pi.zero_apply,smul_zero,add_zero]
  rw [← e]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans_lt b

assert_kernel_only shift_rank
assert_kernel_only endpoint
assert_kernel_only reduced
end
end TetraStereo.Clar.Torus
