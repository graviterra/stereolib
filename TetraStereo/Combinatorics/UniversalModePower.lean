import TetraStereo.Combinatorics.UniversalModeProjectionBase
import Mathlib.Data.Matrix.Mul

/-! # Common quadratic observations in an orthogonal basis

The input labels are arbitrary. The sites may live in any real inner
product space. The use of a matrix of coefficients accommodates signed
sums as well as averages of measured squared lengths.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip Matrix
open scoped InnerProductSpace
noncomputable section

variable {I J : Type} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy (L : Matrix I I ℝ) (p : I → E) :=
  ∑ i, ∑ k, L i k * ⟪p i, p k⟫_ℝ

def applyRows (U : Matrix I I ℝ) (p : I → E) (i : I) := ∑ k, U i k • p k

theorem applyRows_mul (A B : Matrix I I ℝ) (p : I → E) :
    applyRows A (applyRows B p) = applyRows (A * B) p := by
  funext i
  simp only [applyRows,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem applyRows_inv [DecidableEq I] {A B : Matrix I I ℝ} (e : A * B = 1) (p : I → E) :
    applyRows A (applyRows B p) = p := by
  rw [applyRows_mul,e]
  funext i
  simp [applyRows,Matrix.one_apply,ite_smul]

private theorem shuffle (f : I → I → I → I → ℝ) :
    (∑ i, ∑ k, ∑ a, ∑ b, f i k a b) = ∑ a, ∑ b, ∑ k, ∑ i, f i k a b := by
  rw [Finset.sum_comm]
  have swap (g : I → I → I → ℝ) :
      (∑ x, ∑ y, ∑ z, g x y z) = ∑ y, ∑ z, ∑ x, g x y z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  calc
    _ = ∑ k, ∑ a, ∑ b, ∑ i, f i k a b :=
      Finset.sum_congr rfl (fun k _ => swap (fun i a b => f i k a b))
    _ = _ := swap (fun k a b => ∑ i, f i k a b)

theorem change_basis (A L : Matrix I I ℝ) (p : I → E) :
    energy L (applyRows A p) = energy (Aᵀ * L * A) p := by
  simp only [energy,applyRows,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    Finset.mul_sum,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [shuffle,Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

def transform (U : Matrix I I ℝ) (p : I → E) := applyRows Uᵀ p
def powers (U : Matrix I I ℝ) (p : I → E) (m : I) := ‖transform U p m‖^2

theorem energy_diag [DecidableEq I] (w : I → ℝ) (z : I → E) :
    energy (diagonal w) z = ∑ i, w i * ‖z i‖^2 := by
  simp [energy,Matrix.diagonal_apply,ite_mul]

theorem energy_modes [DecidableEq I] {L U : Matrix I I ℝ} {w : I → ℝ}
    (eq : L = U * diagonal w * Uᵀ) (p : I → E) :
    energy L p = ∑ i, w i * powers U p i := by
  unfold powers transform
  rw [← energy_diag,change_basis,transpose_transpose,← eq]

def realize (U : Matrix I I ℝ) (r : I → ℝ) (u : I → V) :=
  applyRows U (fun i => r i • u i)

theorem powers_realize [DecidableEq I] {U : Matrix I I ℝ} (orth : Uᵀ * U = 1)
    (r : I → ℝ) {u : I → V} (unit : ∀ i, ‖u i‖ = 1) (i : I) :
    powers U (realize U r u) i = r i ^ 2 := by
  unfold powers transform realize
  rw [applyRows_inv orth,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs]

theorem realize_apply (U : Matrix I I ℝ) (r : I → ℝ) (u : I → V) (i : I) :
    realize U r u i = project u (fun m => U i m * r m) := by
  simp only [realize,applyRows,project,smul_smul]

assert_kernel_only applyRows_mul
assert_kernel_only applyRows_inv
assert_kernel_only change_basis
assert_kernel_only energy_diag
assert_kernel_only energy_modes
assert_kernel_only powers_realize
assert_kernel_only realize_apply
end
end TetraStereo.Combinatorics.Universal.Mode
