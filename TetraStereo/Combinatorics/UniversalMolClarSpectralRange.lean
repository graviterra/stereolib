import TetraStereo.Combinatorics.UniversalMolClarSpectralCover

/-! # Fixed-cover support in the physical matrix space

A Hermitian matrix is supported on the cover exactly when it is
the image of its compression. For positive inputs, this is the
ensemble support condition used in the sharp order theorem.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  {i k : ℕ}

def restrictCover (M : PhysicalOp J D) : Operator J :=
  decoder J D * M * (decoder J D)ᴴ

theorem restrict_enlarge (M : Operator J) : restrictCover (enlarge D M) = M := by
  rw [restrictCover,enlarge,← Matrix.mul_assoc,← Matrix.mul_assoc,left_inverse,Matrix.one_mul,
    Matrix.mul_assoc,← Matrix.conjTranspose_mul,left_inverse,Matrix.conjTranspose_one,Matrix.mul_one]

theorem enlarge_restrict {M : PhysicalOp J D} (m : M.IsHermitian) (s : Supported M) :
    enlarge D (restrictCover M) = M := by
  have g : M * (projector J D)ᴴ = M := by
    have e := congrArg Matrix.conjTranspose (show projector J D * M = M from s)
    rwa [Matrix.conjTranspose_mul,m.eq] at e
  rw [enlarge,restrictCover,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (decoder J D)ᴴ,
    ← Matrix.conjTranspose_mul]
  change projector J D * M * (projector J D)ᴴ = _
  rw [show projector J D * M = M from s,g]

theorem supported_iff_positive {M : PhysicalOp J D} (m : M.PosSemidef) :
    Supported M ↔ ∃ X : Operator J, X.PosSemidef ∧ M = enlarge D X := by
  constructor
  · intro s
    exact ⟨_,m.mul_mul_conjTranspose_same (decoder J D),(enlarge_restrict m.1 s).symm⟩
  rintro ⟨X,_,rfl⟩
  exact supported_enlarge _

theorem supported_iff (A : Ens (Lab (Fin k) D) i) : Supported (density A) ↔ OnCover A := by
  rw [supported_iff_positive (density_pos A)]
  constructor
  · rintro ⟨X,x,e⟩
    obtain ⟨B,b⟩ := positive_factor x
    refine ⟨_,B,density_eq_iff.mp ?_⟩
    rw [density_prepare,← b,e]
  rintro ⟨_,B,b⟩
  exact ⟨_,density_pos B,(density_eq_iff.mpr b).trans (density_prepare B)⟩

theorem rank_enlarge (M : Operator J) : (enlarge D M).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  conv_lhs => rw [← restrict_enlarge (D := D) M]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem part_rank_enlarge {M : Operator J} (m : M.PosSemidef) :
    (reMatrix (enlarge D M)).rank = (reMatrix M).rank := by
  obtain ⟨A,a⟩ := positive_factor m
  rw [a,← density_prepare,← rank_realPart,← rank_realPart,← Ranks.prepare_part,
    density_prepare,rank_enlarge]

theorem real_enlarge {M : Operator J} (m : M.PosSemidef) :
    IsReal (enlarge D M) ↔ IsReal M := by
  obtain ⟨A,a⟩ := positive_factor m
  have e := Ranks.real_budget_prepare (D := D) A M.rank
  rw [real_budget_iff,real_budget_iff,density_prepare,← a,rank_enlarge,
    and_iff_right le_rfl,and_iff_right le_rfl] at e
  exact e

assert_kernel_only restrict_enlarge
assert_kernel_only enlarge_restrict
assert_kernel_only supported_iff_positive
assert_kernel_only supported_iff
assert_kernel_only rank_enlarge
assert_kernel_only part_rank_enlarge
assert_kernel_only real_enlarge
end
end TetraStereo.Clar.Quantum.Spectral
