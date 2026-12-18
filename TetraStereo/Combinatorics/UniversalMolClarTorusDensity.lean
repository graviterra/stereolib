import TetraStereo.Combinatorics.UniversalMolClarTorusMixed
import TetraStereo.Combinatorics.UniversalMolClarSpectralFactor

/-! # A rank-preserving linear identification of the mixed fiber

Use standard Hermitian density matrices, with the customary order of
row and column indices. The matrix map and its inverse on the range
are sandwich operations by an isometry and its adjoint.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_mul density_apply amplitude positive_factor density_pos)
open scoped Matrix ComplexOrder
variable {h r : ℕ}

def columns (h : ℕ) : Matrix (State h) (Label h) ℂ := Matrix.of (fun x s => code s x)

theorem column_gram (h : ℕ) : (columns h)ᴴ * columns h = 1 := by
  ext s t
  have p := congrFun (congrFun (isometry h).2 s) t
  rw [pull,form_eye,scaled,one_mul,eye] at p
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases n : s = t <;> simpa only [columns,Matrix.conjTranspose_apply,Matrix.of_apply,
    starRingEnd_apply,n,ite_true,ite_false] using p

def embed (h : ℕ) : Matrix (Label h) (Label h) ℂ →ₗ[ℂ] Matrix (State h) (State h) ℂ where
  toFun M := columns h * M * (columns h)ᴴ
  map_add' M N := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul,Matrix.smul_mul];rfl

def restrict (h : ℕ) : Matrix (State h) (State h) ℂ →ₗ[ℂ] Matrix (Label h) (Label h) ℂ where
  toFun M := (columns h)ᴴ * M * columns h
  map_add' M N := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul,Matrix.smul_mul];rfl

theorem restrict_embed (M : Matrix (Label h) (Label h) ℂ) : restrict h (embed h M) = M := by
  change (columns h)ᴴ * (columns h * M * (columns h)ᴴ) * columns h = M
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,column_gram,Matrix.one_mul,Matrix.mul_assoc,
    column_gram,Matrix.mul_one]

theorem embed_injective (h : ℕ) : Function.Injective (embed h) :=
  Function.LeftInverse.injective restrict_embed

theorem embed_rank (M : Matrix (Label h) (Label h) ℂ) : (embed h M).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  conv_lhs => rw [← restrict_embed M]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem amplitude_prepare (A : Ens (Label h) r) :
    amplitude (prepare A) = columns h * amplitude A := by
  ext x j
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem embed_density (A : Ens (Label h) r) : embed h (density A) = density (prepare A) := by
  rw [density_mul,density_mul,amplitude_prepare,Matrix.conjTranspose_mul]
  change columns h * (amplitude A * (amplitude A)ᴴ) * (columns h)ᴴ = _
  simp only [Matrix.mul_assoc]

def fixedDiag (p : Label h → ℂ) : Set (Matrix (Label h) (Label h) ℂ) :=
  {M | M.PosSemidef ∧ ∀ s, M s s = p s}

def mixedSet (A : Ens (Label h) r) : Set (Matrix (State h) (State h) ℂ) :=
  {M | ∃ (t : ℕ) (B : Ens (State h) t),
    Support.TotalSinglet B ∧ SameZ (prepare A) B ∧ M = density B}

def diagonal (A : Ens (Label h) r) (s : Label h) := density A s s

theorem embed_onto (A : Ens (Label h) r) :
    Set.BijOn (embed h) (fixedDiag (diagonal A)) (mixedSet A) := by
  refine ⟨?_,(embed_injective h).injOn,?_⟩
  · rintro M ⟨p,t⟩
    obtain ⟨B,e⟩ := positive_factor p
    refine ⟨_,prepare B,prepare_singlet B,prepare_table.mpr ?_,?_⟩
    · exact fun s => (t s).symm.trans (Matrix.ext_iff.mpr e s s)
    · exact (congrArg (embed h) e).trans (embed_density B)
  rintro _ ⟨t,B,p,z,rfl⟩
  obtain ⟨C,⟨rfl,d⟩,_⟩ := mixed_fiber.mp ⟨p,z⟩
  exact ⟨density C,⟨density_pos C,fun s => (d s).symm⟩,embed_density C⟩

assert_kernel_only column_gram
assert_kernel_only embed_rank
assert_kernel_only embed_density
assert_kernel_only embed_onto
end
end TetraStereo.Clar.Torus
