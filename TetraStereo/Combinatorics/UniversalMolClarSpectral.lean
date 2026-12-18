import TetraStereo.Combinatorics.UniversalMolClarSpectralPure

/-! # Sharp Clar readout orders on standard density matrices

The target is supported on the image of the real fixed-cover
encoding. Both the complex rank and the rank over the reals of
the entrywise real part are ordinary matrix ranks. The rival
need only be a positive semidefinite matrix of trace one.
Marginal size includes every retained spin, including any from
the fixed singlet factors.

See also inertia_min, kernel_criterion, levels_inertia, sharp_cost,
sharp_support, sharp_prices and sharp_levels for the exact signed
spectral statements and witnesses.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {k r s : ℕ}

theorem two_budget_order (D : Type*) [Fintype D] [DecidableEq D]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 1 ≤ s) (t : ℕ) :
    Determines (fun M : PhysicalOp (Fin k) D =>
      Supported M ∧ M.rank ≤ r ∧ (reMatrix M).rank ≤ s) (SameMarginals t) ↔
      2*k + min k (min (1 + Nat.log 2 r) (2 * ((1 + Nat.log 2 s) / 2))) ≤ t :=
  (physical_iff t (fun A => and_congr (supported_iff A) (budget_iff A r s).symm)).trans
    (Ranks.two_budget_order D hk hr hs t)

theorem real_density_order (D : Type*) [Fintype D] [DecidableEq D]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    Determines (fun M : PhysicalOp (Fin k) D =>
      Supported M ∧ M.rank ≤ r ∧ IsReal M) (SameMarginals t) ↔
      2*k + min k (2 * ((1 + Nat.log 2 r) / 2)) ≤ t :=
  (physical_iff t (fun A => and_congr (supported_iff A) (real_budget_iff A r).symm)).trans
    (Ranks.real_density_order D hk hr t)

theorem complex_order (D : Type*) [Fintype D] [DecidableEq D]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    Determines (fun M : PhysicalOp (Fin k) D =>
      Supported M ∧ M.rank ≤ r) (SameMarginals t) ↔
      2*k + min k (1 + Nat.log 2 r) ≤ t :=
  (physical_iff t (fun A => and_congr (supported_iff A) (rank_iff A r).symm)).trans
    (Quantum.exact_order D hk hr t)

theorem real_pure_order (D : Type*) [Fintype D] [DecidableEq D]
    (hk : 1 ≤ k) (t : ℕ) :
    Determines (fun M : PhysicalOp (Fin k) D =>
      Supported M ∧ M.rank ≤ 1 ∧ IsReal M) (SameMarginals t) ↔
      2*k ≤ t := by
  rw [real_density_order D hk le_rfl]
  simp

assert_kernel_only two_budget_order
assert_kernel_only real_density_order
assert_kernel_only complex_order
assert_kernel_only real_pure_order
end
end TetraStereo.Clar.Quantum.Spectral
