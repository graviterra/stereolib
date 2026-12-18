import TetraStereo.Combinatorics.UniversalMolClarSpectralSplit

/-! # Inertia and minimal positive ranks

Restrict a decomposition into a difference of positive matrices
to the positive and negative eigenspaces. In each case the
corresponding matrix becomes positive definite.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {H : Type*} [Fintype H] {M P N : Matrix H H ℂ}

theorem rank_compression {S : Type*} [Fintype S] (E : Matrix H S ℂ)
    (n : N.PosSemidef) (d : (Eᴴ * (P - N) * E).PosDef) : Fintype.card S ≤ P.rank := by
  have a := d.add_posSemidef (n.conjTranspose_mul_mul_same E)
  rw [Matrix.mul_sub,Matrix.sub_mul,sub_add_cancel] at a
  rw [← Matrix.rank_of_isUnit _ a.isUnit]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

variable [DecidableEq H]

theorem spectral_compression (h : M.IsHermitian) (p : H → Prop) :
    let U : Matrix H H ℂ := h.eigenvectorUnitary
    let E := U.submatrix id (Subtype.val : {z // p z} → H)
    Eᴴ * M * E = Matrix.diagonal (fun z : {z // p z} => (h.eigenvalues z.val : ℂ)) := by
  intro U E
  have e : Uᴴ * M * U = Matrix.diagonal (fun z => (h.eigenvalues z : ℂ)) :=
    by
      have e := h.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at e
      exact e
  change (Uᴴ * M * U).submatrix Subtype.val Subtype.val = _
  rw [e, Matrix.submatrix_diagonal _ _ Subtype.val_injective]
  rfl

theorem positive_le (h : M.IsHermitian) (e : M = P - N) (n : N.PosSemidef) :
    positiveCount h ≤ P.rank := by
  let U : Matrix H H ℂ := h.eigenvectorUnitary
  let E := U.submatrix id (Subtype.val : {z // 0 < h.eigenvalues z} → H)
  apply rank_compression E n
  rw [← e]
  have g := spectral_compression h (fun z => 0 < h.eigenvalues z)
  dsimp only at g
  rw [show Eᴴ * M * E = _ from g]
  exact Matrix.PosDef.diagonal fun z => Complex.zero_lt_real.mpr z.property

theorem negative_le (h : M.IsHermitian) (e : M = P - N) (p : P.PosSemidef) :
    negativeCount h ≤ N.rank := by
  let U : Matrix H H ℂ := h.eigenvectorUnitary
  let E := U.submatrix id (Subtype.val : {z // h.eigenvalues z < 0} → H)
  apply rank_compression E p
  rw [← neg_sub,← e,Matrix.mul_neg,Matrix.neg_mul]
  have g := spectral_compression h (fun z => h.eigenvalues z < 0)
  dsimp only at g
  rw [show Eᴴ * M * E = _ from g,Matrix.diagonal_neg]
  apply Matrix.PosDef.diagonal
  intro z
  rw [← Complex.ofReal_neg,Complex.zero_lt_real]
  exact neg_pos.mpr z.property

theorem counts_le (h : M.IsHermitian) (e : M = P - N) (p : P.PosSemidef) (n : N.PosSemidef) :
    positiveCount h ≤ P.rank ∧ negativeCount h ≤ N.rank :=
  ⟨positive_le h e n,negative_le h e p⟩

theorem counts_iff (h : M.IsHermitian) (r s : ℕ) :
    (positiveCount h ≤ r ∧ negativeCount h ≤ s) ↔
      ∃ P N : Matrix H H ℂ, P.PosSemidef ∧ N.PosSemidef ∧ M = P - N ∧ P.rank ≤ r ∧ N.rank ≤ s := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨A,B,e⟩ := spectral_split h
    exact ⟨_,_,density_pos A,density_pos B,e,(density_rank_le A).trans a,(density_rank_le B).trans b⟩
  rintro ⟨P,N,p,n,e,a,b⟩
  exact ⟨(positive_le h e n).trans a,(negative_le h e p).trans b⟩

assert_kernel_only rank_compression
assert_kernel_only spectral_compression
assert_kernel_only counts_le
assert_kernel_only counts_iff
end
end TetraStereo.Clar.Quantum.Spectral
