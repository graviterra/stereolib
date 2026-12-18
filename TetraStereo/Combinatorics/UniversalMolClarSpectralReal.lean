import TetraStereo.Combinatorics.UniversalMolClarSpectralFactor
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Ranks over the real and complex fields

The real-part budget really is the rank over the reals, in the
specified basis. Diagonal reduction proves invariance under scalar
extension without any assumptions on repeated eigenvalues.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {H : Type*} [Fintype H] {i r s : ℕ}

theorem rank_map_field {K F : Type*} [Field K] [Field F] (f : K →+* F) (M : Matrix H H K) :
    (M.map f).rank = M.rank := by
  obtain ⟨L,R,d,h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hu (X : List (TransvectionStruct H K)) :
      IsUnit (X.map TransvectionStruct.toMatrix).prod.det := by simp
  have hv (X : List (TransvectionStruct H K)) :
      IsUnit ((X.map TransvectionStruct.toMatrix).prod.map f).det := by
    rw [← RingHom.mapMatrix_apply, ← f.map_det]
    exact (hu X).map f
  rw [h,Matrix.map_mul,Matrix.map_mul,rank_mul_eq_left_of_isUnit_det _ _ (hu R),
    rank_mul_eq_right_of_isUnit_det _ _ (hu L),rank_mul_eq_left_of_isUnit_det _ _ (hv R),
    rank_mul_eq_right_of_isUnit_det _ _ (hv L),diagonal_map (map_zero f),
    rank_diagonal,rank_diagonal]
  simp

/-- Entrywise real part in the distinguished basis. -/
def reMatrix (M : Matrix H H ℂ) := M.map Complex.re

def IsReal (M : Matrix H H ℂ) := ∀ x y, conj (M x y) = M x y

omit [Fintype H] in
theorem density_realPart (A : Ens H i) :
    density (Ranks.realPart A) = (reMatrix (density A)).map Complex.ofReal := by
  ext x y
  exact Ranks.realPart_gram A y x

omit [Fintype H] in
theorem real_iff (A : Ens H i) : Ranks.RealDensity A ↔ IsReal (density A) := by
  constructor <;> intro h x y <;> exact h y x

theorem rank_realPart (A : Ens H i) :
    (density (Ranks.realPart A)).rank = (reMatrix (density A)).rank := by
  rw [density_realPart]
  exact rank_map_field (algebraMap ℝ ℂ) _

theorem rank_part_iff (A : Ens H i) (s : ℕ) :
    RankAtMost (Ranks.realPart A) s ↔ (reMatrix (density A)).rank ≤ s := by
  rw [rank_iff,rank_realPart]

theorem budget_iff (A : Ens H i) (r s : ℕ) :
    Ranks.Budget A r s ↔ (density A).rank ≤ r ∧ (reMatrix (density A)).rank ≤ s := by
  rw [Ranks.Budget,rank_iff,rank_part_iff]

theorem real_budget_iff (A : Ens H i) (r : ℕ) :
    Ranks.RealBudget A r ↔ (density A).rank ≤ r ∧ IsReal (density A) := by
  rw [Ranks.RealBudget,rank_iff,real_iff]

theorem rank_realPart_upper {M : Matrix H H ℂ} (h : M.PosSemidef) :
    (reMatrix M).rank ≤ 2 * M.rank := by
  obtain ⟨A,a⟩ := positive_factor h
  have b := (rank_part_iff _ _).mp (Ranks.Budget.auto (Ranks.rank_self A)).2
  rwa [← a] at b

assert_kernel_only rank_map_field
assert_kernel_only rank_realPart
assert_kernel_only budget_iff
assert_kernel_only real_budget_iff
assert_kernel_only rank_realPart_upper

/-- The first half of the real-part factor recovers the original
amplitude after undoing the fixed nonzero scaling. -/
theorem rank_realPart_lower {M : Matrix H H ℂ} (h : M.PosSemidef) :
    M.rank ≤ (reMatrix M).rank := by
  obtain ⟨A,a⟩ := positive_factor h
  let W : Matrix (Fin (M.rank + M.rank)) (Fin M.rank) ℂ :=
    Matrix.of fun j q => if j = finSumFinEquiv (Sum.inl q) then Dimer.d⁻¹ else 0
  have e : amplitude A = amplitude (Ranks.realPart A) * W := by
    ext x y
    simp [amplitude,Matrix.mul_apply,W,Ranks.realPart,scale,Ranks.joined,
      mul_assoc]
    rw [mul_left_comm Dimer.d, mul_inv_cancel₀ Dimer.d_ne, mul_one]
  rw [a,← rank_realPart,density_rank,density_rank,e]
  exact Matrix.rank_mul_le_left _ _

theorem rank_sandwich {M : Matrix H H ℂ} (h : M.PosSemidef) :
    M.rank ≤ (reMatrix M).rank ∧ (reMatrix M).rank ≤ 2 * M.rank :=
  ⟨rank_realPart_lower h,rank_realPart_upper h⟩

assert_kernel_only rank_sandwich
end
end TetraStereo.Clar.Quantum.Spectral
