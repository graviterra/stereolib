import TetraStereo.Combinatorics.UniversalMolClarSpectralTables

/-! # Signed spectral counts

The signs are counted with eigenvalue multiplicity on the full
Hermitian operator. Positive and negative parts are factored on
their own supports.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {H : Type*} [Fintype H] [DecidableEq H] {M : Matrix H H ℂ}

def positiveCount (h : M.IsHermitian) := Fintype.card {z // 0 < h.eigenvalues z}

def negativeCount (h : M.IsHermitian) := Fintype.card {z // h.eigenvalues z < 0}

theorem counts_rank (h : M.IsHermitian) : positiveCount h + negativeCount h = M.rank := by
  rw [h.rank_eq_card_non_zero_eigs,positiveCount,negativeCount]
  let e : ({z // 0 < h.eigenvalues z} ⊕ {z // h.eigenvalues z < 0}) ≃
      {z // h.eigenvalues z ≠ 0} :=
    { toFun := Sum.elim (fun z => ⟨z.val,z.property.ne'⟩) (fun z => ⟨z.val,z.property.ne⟩)
      invFun := fun z => if p : 0 < h.eigenvalues z.val then Sum.inl ⟨z.val,p⟩
        else Sum.inr ⟨z.val,lt_of_le_of_ne (le_of_not_gt p) z.property⟩
      left_inv := by
        rintro (z|z)
        · simp [z.property]
        simp [z.property.not_gt]
      right_inv := by
        intro z
        dsimp
        split <;> rfl }
  rw [← Fintype.card_sum]
  exact Fintype.card_congr e

theorem spectral_split (h : M.IsHermitian) :
    ∃ A : Ens H (positiveCount h), ∃ B : Ens H (negativeCount h), M = density A - density B := by
  let f := h.eigenvalues
  let U : Matrix H H ℂ := h.eigenvectorUnitary
  obtain ⟨A,a⟩ := factor U (fun z => max (f z) 0) (fun z => 0 < f z)
    (fun _ => le_max_right _ _) (fun _ n => max_eq_right (le_of_not_gt n))
  obtain ⟨B,b⟩ := factor U (fun z => max (-f z) 0) (fun z => f z < 0)
    (fun _ => le_max_right _ _) (fun _ n => max_eq_right (neg_nonpos.mpr (le_of_not_gt n)))
  refine ⟨A,B,?_⟩
  change M = density A - density B
  rw [← a,← b]
  apply (spectral h).trans
  ext x y
  change weighted U f x y = _
  simp only [weighted,Matrix.of_apply,Matrix.sub_apply,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  have e : f z = max (f z) 0 - max (- f z) 0 := by
    rcases le_total (f z) 0 with l|l
    · rw [max_eq_right l,max_eq_left (neg_nonneg.mpr l),zero_sub,neg_neg]
    rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l),sub_zero]
  conv_lhs => rw [e]
  rw [Complex.ofReal_sub,mul_sub,sub_mul]

assert_kernel_only counts_rank
assert_kernel_only spectral_split
end
end TetraStereo.Clar.Quantum.Spectral
