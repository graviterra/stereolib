import TetraStereo.KernelOnly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Sound completion from a nonsingular square inside a factored matrix. -/
namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {F I J : Type} [Field F]
variable (K : Type) [Fintype K] [DecidableEq K]

def Factors (M : Matrix I J F) : Prop :=
  ∃ L : Matrix I K F, ∃ R : Matrix K J F, M = L * R

variable {K} {M N : Matrix I J F}

theorem cross (h : Factors K M) (f : K → I) (g : K → J)
    (nz : (M.submatrix f g).det ≠ 0) :
    M = M.submatrix id g * (M.submatrix f g)⁻¹ * M.submatrix f id := by
  obtain ⟨L,R,rfl⟩ := h
  let B := (L * R).submatrix f g
  have e : B⁻¹ * L.submatrix f id * R.submatrix id g = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    exact B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr nz)
  have v := mul_eq_one_comm.mp e
  rw [Matrix.submatrix_mul L R id id g Function.bijective_id,
    Matrix.submatrix_mul L R f id id Function.bijective_id]
  change L * R = L * R.submatrix id g * B⁻¹ * (L.submatrix f id * R)
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc B⁻¹,
    ← Matrix.mul_assoc (R.submatrix id g),v,Matrix.one_mul]

theorem unique_entry (h : Factors K M) (k : Factors K N) (i : I) (j : J)
    (f : K → I) (g : K → J) (nz : (M.submatrix f g).det ≠ 0)
    (sq : ∀ a b, M (f a) (g b) = N (f a) (g b))
    (row : ∀ b, M i (g b) = N i (g b)) (col : ∀ a, M (f a) j = N (f a) j) :
    M i j = N i j := by
  have eq : M.submatrix f g = N.submatrix f g := Matrix.ext sq
  have nn : (N.submatrix f g).det ≠ 0 := eq ▸ nz
  calc
    M i j = (M.submatrix id g * (M.submatrix f g)⁻¹ * M.submatrix f id) i j :=
      congrArg (fun Z => Z i j) (cross h f g nz)
    _ = (N.submatrix id g * (N.submatrix f g)⁻¹ * N.submatrix f id) i j := by
      rw [eq]
      simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq,row,col]
    _ = N i j := congrArg (fun Z => Z i j) (cross k f g nn).symm

/-- A finite derivation. Each pivot is certified on the reference matrix alone. -/
inductive Known (K : Type) [Fintype K] [DecidableEq K] (M : Matrix I J F)
    (initial : I → J → Prop) : I → J → Prop where
  | start {i j} : initial i j → Known K M initial i j
  | pivot {i j} (f : K → I) (g : K → J) (nz : (M.submatrix f g).det ≠ 0)
      (sq : ∀ a b, Known K M initial (f a) (g b))
      (row : ∀ b, Known K M initial i (g b))
      (col : ∀ a, Known K M initial (f a) j) : Known K M initial i j

theorem sound {initial : I → J → Prop} (h : Factors K M) (k : Factors K N)
    (base : ∀ i j, initial i j → M i j = N i j)
    {i j} (q : Known K M initial i j) : M i j = N i j := by
  induction q with
  | start a => exact base _ _ a
  | pivot f g nz _ _ _ sq row col => exact unique_entry h k _ _ f g nz sq row col

assert_kernel_only cross
assert_kernel_only unique_entry
assert_kernel_only sound
end
end TetraStereo.Four.Completion
