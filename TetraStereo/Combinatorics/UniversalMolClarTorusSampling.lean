import TetraStereo.Combinatorics.UniversalMolClarTorusConvex

/-! # The row test for a rank factor

For X with r columns, the square-matrix argument of diag(X H Xᴴ) has
complex dimension r². Coordinates with zero prescribed weight can be
discarded. The extremality argument below will prove injectivity of
this linear map for every minimal factor of an extreme point.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_apply density_mul)
open scoped Matrix ComplexOrder
variable {h r : ℕ} {w : Label h → ℂ}

abbrev Rows (h r : ℕ) := Matrix (Label h) (Fin r) ℂ
abbrev Square (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Coord (h : ℕ) := Matrix (Label h) (Label h) ℂ

def sample (X : Rows h r) : Square r →ₗ[ℂ] (Label h → ℂ) where
  toFun M i := (X * M * Xᴴ) i i
  map_add' M N := by rw [Matrix.mul_add,Matrix.add_mul];rfl
  map_smul' a M := by rw [Matrix.mul_smul,Matrix.smul_mul];rfl

theorem sample_apply (X : Rows h r) (M : Square r) (s : Label h) :
    sample X M s = (X * M * Xᴴ) s s := rfl

theorem sample_adjoint (X : Rows h r) (M : Square r) (s : Label h) :
    sample X Mᴴ s = conj (sample X M s) := by
  change _ = (X * M * Xᴴ)ᴴ s s
  rw [sample_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem left_inverse {X : Rows h r} (m : X.rank = r) :
    ∃ Y : Matrix (Fin r) (Label h) ℂ, Y * X = 1 := by
  have k := X.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at k
  unfold Matrix.rank at m
  have t : X.mulVecLin.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨Y,e⟩ := X.mulVecLin.exists_leftInverse_of_injective t
  refine ⟨Y.toMatrix',Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_one]
  exact e

theorem recover_square {X : Rows h r} {Y : Matrix (Fin r) (Label h) ℂ}
    (e : Y * X = 1) (M : Square r) : Y * (X * M * Xᴴ) * Yᴴ = M := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.one_mul,Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul,e,Matrix.conjTranspose_one,Matrix.mul_one]

theorem unseen {X : Rows h r} (m : X * Xᴴ ∈ body w)
    {s : Label h} (z : w s = 0) (M : Square r) : sample X M s = 0 := by
  have a : (X * Xᴴ) s s = 0 := by rw [m.2,diag_entry,z];simp
  have b : ∀ i, X s i = 0 := (Support.row_zero X s).mp (by
    rw [← density_apply,density_mul]
    exact a)
  simp [sample_apply,Matrix.mul_apply,b]

def active_sample (w : Label h → ℂ) (X : Rows h r) : Square r →ₗ[ℂ] (Active w → ℂ) where
  toFun M s := sample X M s.val
  map_add' M N := by rw [map_add];rfl
  map_smul' a M := by rw [map_smul];rfl

theorem sample_bound {X : Rows h r} (m : X * Xᴴ ∈ body w)
    (i : Function.Injective (sample X)) : r^2 ≤ count w := by
  have t : Function.Injective (active_sample w X) := by
    intro A B e
    apply i
    funext s
    by_cases n : w s = 0
    · rw [unseen m n,unseen m n]
    exact congrFun e ⟨s,n⟩
  have j := LinearMap.finrank_le_finrank_of_injective t
  simpa only [Module.finrank_matrix,Module.finrank_self,mul_one,Module.finrank_pi,
    Fintype.card_fin,sq] using j

assert_kernel_only left_inverse
assert_kernel_only recover_square
assert_kernel_only sample_bound
end
end TetraStereo.Clar.Torus
