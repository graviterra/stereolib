import TetraStereo.Combinatorics.UniversalMolClarTorusDensity

/-! # The uniform physical table and the complex correlation matrices

The unit trace follows from a common coefficient diagonal of 2^(-h).
Multiplication by this scalar and embedding define a linear bijection
from the correlation-matrix set to the total-singlet mixed fiber.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_apply)
open scoped Matrix ComplexOrder
variable {h : ℕ}

def flat (h : ℕ) : Label h → ℂ := fun _ => Dimer.d ^ h
def uniform (h : ℕ) := superpose (flat h)
def share (h : ℕ) := (2:ℝ) ^ h

theorem label_count (h : ℕ) : Fintype.card (Label h) = 2^h := by
  simp [Label]

theorem share_pos (h : ℕ) : 0 < share h := pow_pos (by norm_num) h

theorem flat_ne (s : Label h) : flat h s ≠ 0 := pow_ne_zero _ Dimer.d_ne
theorem flat_real (s : Label h) : conj (flat h s) = flat h s := by simp [flat]
theorem flat_norm (s : Label h) : Complex.normSq (flat h s) = (share h)⁻¹ := by
  rw [flat,map_pow,Circle.d_norm,share,inv_pow]

theorem flat_unit (h : ℕ) : energy (vector (flat h)) = 1 := by
  simp only [energy,vector,Fintype.card_fin,Nat.cast_one,one_mul,flat_norm,sum_const,card_univ,label_count,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_inv_cancel₀ (share_pos _).ne'

theorem uniform_unit (h : ℕ) : energy (vector (uniform h)) = 1 := by
  rw [uniform,← prepare_pure,prepare_energy,flat_unit]

theorem uniform_singlet (h : ℕ) : Support.Invariant (uniform h) :=
  Support.member_invariant (superpose_mem _)

theorem flat_diagonal (s : Label h) :
    diagonal (vector (flat h)) s = ((share h)⁻¹ : ℝ) := by
  rw [diagonal,density_apply,Support.row_mass]
  simp [vector,flat_norm]

def correlation (h : ℕ) : Set (Matrix (Label h) (Label h) ℂ) := fixedDiag (fun _ => 1)

def shrink (h : ℕ) : Matrix (Label h) (Label h) ℂ →ₗ[ℂ] Matrix (Label h) (Label h) ℂ :=
  (share h)⁻¹ • LinearMap.id

theorem shrink_apply (M : Matrix (Label h) (Label h) ℂ) : shrink h M = (share h)⁻¹ • M := rfl

theorem shrink_bijective (h : ℕ) :
    Set.BijOn (shrink h) (correlation h) (fixedDiag (diagonal (vector (flat h)))) := by
  have t := share_pos h
  refine ⟨?_,?_,?_⟩
  · rintro M ⟨p,z⟩
    refine ⟨p.smul (inv_nonneg.mpr t.le),fun s => ?_⟩
    rw [shrink_apply,Matrix.smul_apply,z,Complex.real_smul,mul_one,flat_diagonal]
  · intro M _ N _ e
    exact smul_right_injective _ (inv_ne_zero t.ne') e
  · rintro M ⟨p,z⟩
    refine ⟨share h • M,⟨p.smul t.le,fun s => ?_⟩,inv_smul_smul₀ t.ne' M⟩
    rw [Matrix.smul_apply,z,flat_diagonal,Complex.real_smul,← Complex.ofReal_mul,
      mul_inv_cancel₀ t.ne',Complex.ofReal_one]

def fromCorrelation (h : ℕ) := (embed h).comp (shrink h)

theorem correlation_fiber (h : ℕ) :
    Set.BijOn (fromCorrelation h) (correlation h) (mixedSet (vector (flat h))) :=
  (embed_onto _).comp (shrink_bijective h)

theorem rank_scale (a : ℝ) (n : a ≠ 0) (M : Matrix (Label h) (Label h) ℂ) :
    (a • M).rank = M.rank := by
  have k (b : ℝ) (N : Matrix (Label h) (Label h) ℂ) : (b • N).rank ≤ N.rank := by
    have e : b • N = (b • (1 : Matrix (Label h) (Label h) ℂ)) * N := by
      rw [Matrix.smul_mul,Matrix.one_mul]
    rw [e]
    exact Matrix.rank_mul_le_right _ _
  exact le_antisymm (k a M) (by simpa only [inv_smul_smul₀ n] using k a⁻¹ (a • M))

theorem correlation_rank (M : Matrix (Label h) (Label h) ℂ) :
    (fromCorrelation h M).rank = M.rank := by
  rw [fromCorrelation,LinearMap.comp_apply,embed_rank,shrink_apply,
    rank_scale _ (inv_ne_zero (share_pos _).ne')]

assert_kernel_only uniform_unit
assert_kernel_only uniform_singlet
assert_kernel_only correlation_fiber
assert_kernel_only correlation_rank
end
end TetraStereo.Clar.Torus
