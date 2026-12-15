import TetraStereo.KernelOnly
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian

/-! # Shared orthogonal coordinates for commuting symmetric observations

Each column is chosen in a joint eigenspace. Repeated eigenvalues of
an individual observation do not require a generic perturbation.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open Matrix Module.End
open scoped Matrix Function
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq I] in
private theorem joint_basis (T : J → Module.End ℝ (EuclideanSpace ℝ I))
    (sym : ∀ j, (T j).IsSymmetric) (comm : Pairwise (Commute on T)) :
    ∃ (B : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (w : J → I → ℝ),
      ∀ j i, T j (B i) = w j i • B i := by
  classical
  let V (χ : J → ℝ) := ⨅ j, eigenspace (T j) (χ j)
  let K := {χ : J → ℝ // V χ ≠ ⊥}
  have ev (χ : K) (j : J) : eigenspace (T j) (χ.val j) ≠ ⊥ := by
    intro h
    apply χ.property
    exact bot_unique ((iInf_le (fun k => eigenspace (T k) (χ.val k)) j).trans h.le)
  let pick (χ : K) (j : J) : (T j).Eigenvalues := ⟨χ.val j,ev χ j⟩
  have inj : Function.Injective pick := by
    intro χ ψ h
    exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j))
  letI : Fintype K := Fintype.ofInjective pick inj
  have orth := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces sym).comp
    (Subtype.val_injective (p:=fun χ => V χ ≠ ⊥))
  have full : DirectSum.IsInternal (fun χ : K => V χ.val) := by
    apply orth.isInternal_iff.mpr
    rw [Submodule.orthogonal_eq_bot_iff]
    change (⨆ χ : K, V χ.val) = ⊤
    rw [iSup_ne_bot_subtype]
    exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute sym comm
  have dim : Module.finrank ℝ (EuclideanSpace ℝ I) = Fintype.card I := finrank_euclideanSpace
  let basis := full.subordinateOrthonormalBasis dim orth
  let idx := fun i => full.subordinateOrthonormalBasisIndex dim i orth
  let e := (Fintype.equivFin I).symm
  refine ⟨basis.reindex e,fun j i => (idx (e.symm i)).val j,fun j i => ?_⟩
  rw [OrthonormalBasis.reindex_apply,← mem_eigenspace_iff]
  exact (Submodule.mem_iInf _).mp
    (full.subordinateOrthonormalBasis_subordinate dim (e.symm i) orth) j

theorem simultaneous (L : J → Matrix I I ℝ) (sym : ∀ j, (L j).IsHermitian)
    (comm : ∀ j k, Commute (L j) (L k)) :
    ∃ (U : Matrix I I ℝ) (w : J → I → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ ∀ j, L j = U * diagonal (w j) * Uᵀ := by
  let T := fun j => (L j).toEuclideanLin
  have hs : ∀ j, (T j).IsSymmetric := fun j => Matrix.isHermitian_iff_isSymmetric.mp (sym j)
  have hc : Pairwise (Commute on T) := fun j k _ => (comm j k).map (toLpLinAlgEquiv 2)
  obtain ⟨B,w,h⟩ := joint_basis T hs hc
  let U := (EuclideanSpace.basisFun I ℝ).toBasis.toMatrix B.toBasis
  have orth : U ∈ Matrix.orthogonalGroup I ℝ :=
    (EuclideanSpace.basisFun I ℝ).toMatrix_orthonormalBasis_mem_orthogonal B
  have right : U * Uᵀ = 1 := (mem_orthogonalGroup_iff I ℝ).mp orth
  refine ⟨U,w,(mem_orthogonalGroup_iff' I ℝ).mp orth,right,fun j => ?_⟩
  have eq : L j * U = U * diagonal (w j) := by
    ext r i
    rw [mul_diagonal,mul_comm]
    have e : L j *ᵥ ⇑(B i) = w j i • ⇑(B i) := by
      exact congrArg (fun z : EuclideanSpace ℝ I => ⇑z) (h j i)
    exact congrFun e r
  rw [← eq,Matrix.mul_assoc,right,Matrix.mul_one]

assert_kernel_only simultaneous
end
end TetraStereo.Combinatorics.Universal.Mode
