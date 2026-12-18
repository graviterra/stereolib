import TetraStereo.Combinatorics.UniversalMolClarSupportApproximation
import TetraStereo.Combinatorics.UniversalMolClarSupportPhases
import TetraStereo.Combinatorics.UniversalMolClarSupportWitness

/-! # Quantitative support leakage for arbitrary singlet ensembles

The reconstruction error is the squared Frobenius distance between
ensemble factors with the same number of columns. In the Hilbert-space
formulation it bounds the corresponding orthogonal projection error.
No independence of the double-drawing incidence columns is assumed.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → V → Prop}
  {m r : ℕ} {A : Ens (Spin V) r} {f : Spin V → ℂ}

theorem invariant_approx (d : TwoDegenerate E) (h : Invariant f)
    (t : Fintype.card V ≤ 2*m) :
    ∃ g ∈ span E univ, mass (f-g) ≤ coefficient m * loss E univ f :=
  approximate d h.regular (by rwa [card_univ])

theorem mass_columns (A : Ens (Spin V) r) :
    energy A = ∑ j, mass (ket A j) := by
  unfold energy mass ket
  rw [sum_comm]

theorem loss_columns (E : V → V → Prop) (A : Ens (Spin V) r) :
    leak (Admissible E univ) A = ∑ j, loss E univ (ket A j) := by
  unfold loss
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases n : Admissible E univ x <;> simp [mark,n,ket]

def assemble (g : Fin r → Spin V → ℂ) : Ens (Spin V) r := fun x j => g j x

theorem regular_approx (d : TwoDegenerate E) (h : ∀ j, Regular univ (ket A j))
    (t : Fintype.card V ≤ 2*m) :
    ∃ B, InSpan E B ∧ energy (A-B) ≤ coefficient m * leak (Admissible E univ) A := by
  have p (j : Fin r) : ∃ g ∈ span E univ,
      mass (ket A j - g) ≤ coefficient m * loss E univ (ket A j) :=
    approximate d (h j) (by rwa [card_univ])
  choose g u v using p
  refine ⟨assemble g,fun j => u j,?_⟩
  rw [mass_columns,loss_columns,mul_sum]
  exact sum_le_sum fun j _ => v j

theorem singlet_approx (d : TwoDegenerate E) (h : TotalSinglet A)
    (t : Fintype.card V ≤ 2*m) :
    ∃ B, InSpan E B ∧ energy (A-B) ≤ coefficient m * leak (Admissible E univ) A :=
  regular_approx d (fun j => (total_iff.mp h j).regular) t

section
variable {I : Type*} [Fintype I] [DecidableEq I] {G : I → I → Prop}
  {B : Ens (Bits I) r}

theorem chart_approx (c : Chart G) (h : TotalSinglet B) :
    ∃ D, Drawn G D ∧
      energy (B-D) ≤ coefficient (Fintype.card I) * leak (Admissible (graph G) univ) B := by
  have t : Fintype.card (Sites I) ≤ 2 * Fintype.card I := by
    simp [Sites,two_mul]
  obtain ⟨D,u,v⟩ := singlet_approx (chart_two c) h t
  exact ⟨D,drawn_iff.mpr u,v⟩

end

assert_kernel_only invariant_approx
assert_kernel_only regular_approx

assert_kernel_only singlet_approx
assert_kernel_only chart_approx
end
end TetraStereo.Clar.Support
