import TetraStereo.Combinatorics.UniversalMolClarSpectralCompression

/-! # Inertia of a missing Pauli sector

The Pauli traces of a Hermitian operator with no terms through Y
weight m supply a gap of at least 2^m in each signed spectral
count. We pass through the exact positive and negative factors
and the compression inequality on their Pauli tables.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Operator J} {m d : ℕ}

theorem trace_mom (h : M.IsHermitian) (w : Word J) :
    (mom M w : ℂ) = (M * Matrix.of (matrix w)).trace := by
  obtain ⟨A,B,e⟩ := spectral_split h
  rw [e,mom_sub,Pi.sub_apply,mom_density,mom_density,Complex.ofReal_sub,moments,moments,
    read_trace,read_trace,sub_mul,Matrix.trace_sub]

theorem mom_zero_iff (h : M.IsHermitian) : mom M = 0 ↔ M = 0 := by
  obtain ⟨A,B,e⟩ := spectral_split h
  rw [e,mom_sub,mom_density,mom_density,sub_eq_zero,sub_eq_zero,tomography,density_eq_iff]

theorem mom_eq_iff (h : M.IsHermitian) (g : N.IsHermitian) : mom M = mom N ↔ M = N := by
  rw [← sub_eq_zero,← mom_sub,mom_zero_iff (h.sub g),sub_eq_zero]

theorem inertia (h : M.IsHermitian) (nz : M ≠ 0)
    (miss : ∀ w, (yset w).card ≤ m → mom M w = 0) :
    2^m ≤ positiveCount h ∧ 2^m ≤ negativeCount h := by
  obtain ⟨A,B,e⟩ := spectral_split h
  have ne : table A ≠ table B := by
    rw [Ne,tomography,← density_eq_iff,← sub_eq_zero,← e]
    exact nz
  have agree (w) (hw : (yset w).card ≤ m) : table A w = table B w := by
    have a := miss w hw
    rwa [e,mom_sub,mom_density,mom_density,Pi.sub_apply,sub_eq_zero] at a
  exact ⟨distinct_rank (ensemble_rank A) (ensemble_rank B) agree ne,
    distinct_rank (ensemble_rank B) (ensemble_rank A) (fun w hw => (agree w hw).symm) ne.symm⟩

/-- Strict signs, with eigenvalue multiplicities, for minimum Y weight d. -/
theorem inertia_min (h : M.IsHermitian) (nz : M ≠ 0) (hd : 1 ≤ d)
    (miss : ∀ w, (M * Matrix.of (matrix w)).trace ≠ 0 → d ≤ (yset w).card) :
    2^(d-1) ≤ Fintype.card {z // 0 < h.eigenvalues z} ∧
    2^(d-1) ≤ Fintype.card {z // h.eigenvalues z < 0} := by
  apply inertia (m := d-1) h nz
  intro w le
  have a : (M * Matrix.of (matrix w)).trace = 0 := by
    by_contra ne
    have := miss w ne
    omega
  rw [mom,a,Complex.zero_re]

theorem inertia_cost (h : M.IsHermitian) (nz : M ≠ 0)
    (miss : ∀ w, cost w ≤ 2 * Fintype.card J + m → mom M w = 0) :
    2^m ≤ positiveCount h ∧ 2^m ≤ negativeCount h := by
  refine inertia h nz fun w le => miss w ?_
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (card_le_univ _)) le

theorem rank_inertia (h : M.IsHermitian) (nz : M ≠ 0)
    (miss : ∀ w, (yset w).card ≤ m → mom M w = 0) :
    2^(m+1) ≤ M.rank := by
  obtain ⟨a,b⟩ := inertia h nz miss
  rw [← counts_rank h,pow_succ,mul_two]
  exact Nat.add_le_add a b

assert_kernel_only trace_mom
assert_kernel_only mom_eq_iff
assert_kernel_only inertia
assert_kernel_only inertia_min
assert_kernel_only inertia_cost
assert_kernel_only rank_inertia
end
end TetraStereo.Clar.Quantum.Spectral
