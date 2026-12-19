import TetraStereo.Combinatorics.UniversalSpinShift

/-!
# A sign-definite test for a shared spectral witness

For a finite family of symmetric operators, the negative sum of their
squares has no positive eigenvalue. Its zero space is precisely the
intersection of their zero spaces. The operators need not commute.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Module.End LinearMap

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section Family
variable {ι : Type} [Fintype ι] (T : ι → Module.End ℂ V)
    (ht : ∀ i, (T i).IsSymmetric)

def rejectAll : Module.End ℂ V := -(∑ i, T i * T i)

include ht

theorem rejectAll_symm : (rejectAll T).IsSymmetric := by
  rw [rejectAll, ← zero_sub]
  exact IsSymmetric.zero.sub (isSymmetric_sum _ fun i _ =>
    (ht i).mul_of_commute (ht i) (Commute.refl _))

theorem rejectAll_inner (x : V) :
    inner ℂ x (rejectAll T x) = -Complex.ofReal (∑ i, ‖T i x‖ ^ 2) := by
  rw [rejectAll, neg_apply, LinearMap.sum_apply, inner_neg_right, inner_sum, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.End.mul_apply, ← ht i x (T i x), inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem rejectAll_space : eigenspace (rejectAll T) 0 = ⨅ i, eigenspace (T i) 0 := by
  ext x
  simp only [mem_eigenspace_iff, Submodule.mem_iInf, zero_smul]
  constructor
  · intro hx
    have eq := rejectAll_inner T ht x
    rw [hx, inner_zero_right, eq_comm, neg_eq_zero, Complex.ofReal_eq_zero] at eq
    intro i
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖T j x‖)).mp
      eq i (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp z)
  · intro hx
    simp [rejectAll, LinearMap.sum_apply, Module.End.mul_apply, hx]

theorem rejectAll_le : ∀ z : ℂ, (rejectAll T).HasEigenvalue z → z.re ≤ 0 := by
  intro z hz
  obtain ⟨x, hx, nx⟩ := hz.exists_hasEigenvector
  have eq := rejectAll_inner T ht x
  rw [mem_eigenspace_iff.mp hx, inner_smul_right, inner_self_eq_norm_sq_to_K] at eq
  change z * (Complex.ofReal ‖x‖) ^ 2 = _ at eq
  rw [← Complex.ofReal_pow] at eq
  have val := congrArg Complex.re eq
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re, Complex.ofReal_re] at val
  apply nonpos_of_mul_nonpos_left _ (sq_pos_of_pos (norm_pos_iff.mpr nx))
  rw [val]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Family

variable (A B : Module.End ℂ V) (ha : A.IsSymmetric) (hb : B.IsSymmetric)

def reject : Module.End ℂ V := -(A*A) - B*B

private def pair (i : Bool) : Module.End ℂ V := if i then A else B

private theorem pair_eq : reject A B = rejectAll (pair A B) := by
  simp [reject, rejectAll, pair, sub_eq_add_neg, add_comm]

include ha hb

private theorem pair_symm (i : Bool) : (pair A B i).IsSymmetric := by
  cases i
  · exact hb
  · exact ha

theorem reject_symm : (reject A B).IsSymmetric := by
  rw [pair_eq]
  exact rejectAll_symm _ (pair_symm A B ha hb)

theorem reject_space :
    eigenspace (reject A B) 0 = eigenspace A 0 ⊓ eigenspace B 0 := by
  rw [pair_eq, rejectAll_space _ (pair_symm A B ha hb), iInf_bool_eq]
  rfl

theorem reject_le : ∀ z : ℂ, (reject A B).HasEigenvalue z → z.re ≤ 0 := by
  rw [pair_eq]
  exact rejectAll_le _ (pair_symm A B ha hb)

assert_kernel_only rejectAll_symm
assert_kernel_only rejectAll_inner
assert_kernel_only rejectAll_space
assert_kernel_only rejectAll_le
assert_kernel_only reject_symm
assert_kernel_only reject_space
assert_kernel_only reject_le

end TetraStereo.Combinatorics.SpinReturn.Positive
