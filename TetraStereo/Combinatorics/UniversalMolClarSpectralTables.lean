import TetraStereo.Combinatorics.UniversalMolClarSpectralReal

/-! # Pauli tables as traces of positive Hermitian matrices

The compression conditions are equivalent to existence of a
positive semidefinite matrix realizing the table with the stated
ordinary rank constraints. No trace normalization is implicit.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {i r s : ℕ}

abbrev Operator (J : Type*) := Matrix (Spin J) (Spin J) ℂ

def mom (M : Operator J) : Table J := fun w => (M * Matrix.of (matrix w)).trace.re

theorem mom_density (A : Ens (Spin J) i) : mom (density A) = table A := by
  funext w
  rw [mom,table,read_trace]

theorem mom_sub (M N : Operator J) : mom (M - N) = mom M - mom N := by
  funext w
  rw [mom,sub_mul,Matrix.trace_sub,Complex.sub_re]
  rfl

theorem mom_psd_eq_iff {M N : Operator J} (h : M.PosSemidef) (g : N.PosSemidef) :
    mom M = mom N ↔ M = N := by
  obtain ⟨A,a⟩ := positive_factor h
  obtain ⟨B,b⟩ := positive_factor g
  rw [a,b,mom_density,mom_density,tomography,density_eq_iff]

theorem rankBound_iff (T : Table J) (r : ℕ) :
    RankBound T r ↔ ∃ M : Operator J, M.PosSemidef ∧ M.rank ≤ r ∧ mom M = T := by
  rw [Quantum.rank_iff]
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨_,density_pos A,density_rank_le A,mom_density A⟩
  rintro ⟨M,h,le,rfl⟩
  obtain ⟨A,rfl⟩ := positive_factor_iff.mp ⟨h,le⟩
  exact ⟨A,(mom_density A).symm⟩

theorem hasRank_iff (T : Table J) (r : ℕ) :
    Ranks.HasRank T r ↔ ∃ M : Operator J, M.PosSemidef ∧ M.rank ≤ r ∧ mom M = T := by
  constructor
  · rintro ⟨i,le,h⟩
    obtain ⟨M,g,d,e⟩ := (rankBound_iff _ _).mp h
    exact ⟨M,g,d.trans le,e⟩
  exact fun h => ⟨r,le_rfl,(rankBound_iff _ _).mpr h⟩

theorem limits_iff (T : Table J) (r s : ℕ) :
    Ranks.Limits T r s ↔ ∃ M : Operator J,
      M.PosSemidef ∧ M.rank ≤ r ∧ (reMatrix M).rank ≤ s ∧ mom M = T := by
  constructor
  · intro h
    obtain ⟨M,g,le,e⟩ := (hasRank_iff _ _).mp h.1
    refine ⟨M,g,le,?_,e⟩
    obtain ⟨A,a⟩ := positive_factor g
    rw [← e,a,mom_density,Ranks.table_limits,budget_iff] at h
    rw [a]
    exact h.2
  rintro ⟨M,g,le,d,rfl⟩
  obtain ⟨A,a⟩ := positive_factor g
  rw [a,mom_density,Ranks.table_limits,budget_iff,← a]
  exact ⟨le,d⟩

theorem realLimit_iff (T : Table J) (r : ℕ) :
    Ranks.RealLimit T r ↔ ∃ M : Operator J,
      M.PosSemidef ∧ M.rank ≤ r ∧ IsReal M ∧ mom M = T := by
  constructor
  · intro h
    obtain ⟨M,g,le,e⟩ := (hasRank_iff _ _).mp h.1
    refine ⟨M,g,le,?_,e⟩
    obtain ⟨A,a⟩ := positive_factor g
    rw [← e,a,mom_density,Ranks.table_real,real_budget_iff] at h
    rw [a]
    exact h.2
  rintro ⟨M,g,le,d,rfl⟩
  obtain ⟨A,a⟩ := positive_factor g
  rw [a,mom_density,Ranks.table_real,real_budget_iff,← a]
  exact ⟨le,d⟩

assert_kernel_only mom_psd_eq_iff
assert_kernel_only rankBound_iff
assert_kernel_only hasRank_iff
assert_kernel_only limits_iff
assert_kernel_only realLimit_iff
end
end TetraStereo.Clar.Quantum.Spectral
