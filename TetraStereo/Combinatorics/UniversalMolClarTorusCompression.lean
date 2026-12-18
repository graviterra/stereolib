import TetraStereo.Combinatorics.UniversalMolClarTorusSampling

/-! # Compression to active coordinates

Multiplication by the nonzero row weights takes a unit-diagonal
correlation matrix to the prescribed diagonal, with zero rows inserted
at the inactive labels. The reciprocal scaling is a left inverse.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density_apply positive_factor)
open scoped Matrix ComplexOrder
variable {h n : ℕ} {w : Label h → ℂ}

def spread (e : Fin n ≃ Active w) : Rows h n :=
  Matrix.of fun s j => if s = (e j).val then w s else 0

def gather (e : Fin n ≃ Active w) : Matrix (Fin n) (Label h) ℂ :=
  Matrix.of fun i s => if s = (e i).val then (w s)⁻¹ else 0

theorem spread_at (e : Fin n ≃ Active w) (i j : Fin n) :
    spread e (e i).val j = if j = i then w (e i).val else 0 := by
  have t : (e i).val = (e j).val ↔ j = i := by
    rw [← Subtype.ext_iff,e.injective.eq_iff,eq_comm]
  simp [spread,t]

theorem gather_row {I : Type*} (e : Fin n ≃ Active w) (M : Matrix (Label h) I ℂ)
    (i : Fin n) (j : I) :
    (gather e * M) i j = (w (e i).val)⁻¹ * M (e i).val j := by
  simp [Matrix.mul_apply,gather,ite_mul]

theorem spread_row {I : Type*} (e : Fin n ≃ Active w) (M : Matrix (Fin n) I ℂ)
    (i : Fin n) (j : I) :
    (spread e * M) (e i).val j = w (e i).val * M i j := by
  simp [Matrix.mul_apply,spread_at,ite_mul]

theorem gather_left (e : Fin n ≃ Active w) : gather e * spread e = 1 := by
  ext i j
  rw [gather_row,spread_at,Matrix.one_apply]
  by_cases a : i = j
  · rw [a,if_pos rfl,if_pos rfl,inv_mul_cancel₀ (e j).property]
  rw [if_neg a,if_neg (Ne.symm a),mul_zero]

theorem spread_entry (e : Fin n ≃ Active w) (M : Square n) (i j : Fin n) :
    (spread e * M * (spread e)ᴴ) (e i).val (e j).val =
      w (e i).val * M i j * conj (w (e j).val) := by
  rw [Matrix.mul_apply]
  simp [spread_row,Matrix.conjTranspose_apply,spread_at,apply_ite (starRingEnd ℂ),mul_ite]

theorem gather_entry (e : Fin n ≃ Active w) (M : Coord h) (i j : Fin n) :
    (gather e * M * (gather e)ᴴ) i j =
      (w (e i).val)⁻¹ * M (e i).val (e j).val * conj (w (e j).val)⁻¹ := by
  rw [Matrix.mul_apply]
  simp only [gather_row,Matrix.conjTranspose_apply,starRingEnd_apply]
  simp [gather,apply_ite (starRingEnd ℂ),mul_ite]

theorem absent {M : Coord h} (m : M ∈ body w) {s : Label h} (n : w s = 0) (t : Label h) :
    M s t = 0 := by
  obtain ⟨F,e⟩ := positive_factor m.1
  have z : M s s = 0 := by rw [m.2,diag_entry,n];simp
  rw [e,density_apply] at z
  simp [e,density_apply,Inertia.gram,(Support.row_zero F s).mp z]

theorem restore (e : Fin n ≃ Active w) {M : Coord h} (m : M ∈ body w) :
    spread e * (gather e * M * (gather e)ᴴ) * (spread e)ᴴ = M := by
  have p : spread e * gather e * M = M := by
    rw [Matrix.mul_assoc]
    ext s t
    by_cases z : w s = 0
    · simp [Matrix.mul_apply,spread,z,absent m z]
    obtain ⟨i,q⟩ := e.surjective ⟨s,z⟩
    rw [← show (e i).val = s from congrArg Subtype.val q,spread_row,gather_row,
      ← mul_assoc,mul_inv_cancel₀ (e i).property,one_mul]
  have q := congrArg Matrix.conjTranspose p
  rw [Matrix.conjTranspose_mul,m.1.isHermitian.eq] at q
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,p,Matrix.mul_assoc,← Matrix.conjTranspose_mul,q]

assert_kernel_only gather_left
assert_kernel_only spread_entry
assert_kernel_only restore
end
end TetraStereo.Clar.Torus
