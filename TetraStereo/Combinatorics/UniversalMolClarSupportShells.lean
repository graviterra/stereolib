import TetraStereo.Combinatorics.UniversalMolClarSupportLayers

/-! # Exact symmetric mass on a pair or a triple

The fluctuation identity gives the symmetric-sector weight on each
nonconstant layer. For a triple the total equals twice the probability
of a locally constant substring. For a pair the factor is three halves.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [DecidableEq V]
  {S K : Finset V} {i a b : V} {f : Spin V → ℂ}

theorem pair_card (d : i ≠ a) : (({i,a} : Finset V).card : ℝ) = 2 := by simp [d]

theorem triple_count (d : i ≠ a) (e : i ≠ b) (r : a ≠ b) :
    (({i,a,b} : Finset V).card : ℝ) = 3 := by norm_num [d,e,r]

variable [Fintype V]

theorem shell_two (d : i ≠ a) (k : ({i,a} : Finset V) ⊆ S)
    (h : Regular S f) (s : Symmetric {i,a} f) :
    mass f = (3/2) * ∑ x ∈ shell {i,a}, Complex.normSq (f x) := by
  have y := local_mass h k s (show a ∈ ({i,a} : Finset V) by simp)
  rw [pair_card d] at y
  rw [mass,layer_two d,sum_add_distrib]
  linarith

theorem shell_three (d : i ≠ a) (e : i ≠ b) (r : a ≠ b)
    (k : ({i,a,b} : Finset V) ⊆ S) (h : Regular S f) (s : Symmetric {i,a,b} f) :
    mass f = 2 * ∑ x ∈ shell {i,a,b}, Complex.normSq (f x) := by
  have p := local_mass h k s (show i ∈ ({i,a,b} : Finset V) by simp)
  have q := local_mass h k s (show a ∈ ({i,a,b} : Finset V) by simp)
  have t := local_mass h k s (show b ∈ ({i,a,b} : Finset V) by simp)
  rw [triple_count d e r] at p q t
  rw [mass,layer_three d e r]
  simp only [sum_add_distrib]
  linarith

theorem shell_project (K : Finset V) (f : Spin V → ℂ) :
    ∑ x ∈ shell K, Complex.normSq (project K f x) = ∑ x ∈ shell K, Complex.normSq (f x) :=
  sum_congr rfl fun _ hx => congrArg Complex.normSq ((mem_shell.mp hx).project f)

theorem two_project (d : i ≠ a) (k : ({i,a} : Finset V) ⊆ S)
    (h : Regular S f) :
    mass (project {i,a} f) = (3/2) * ∑ x ∈ shell {i,a}, Complex.normSq (f x) := by
  rw [shell_two d k (h.project k) (project_symmetric _ _),shell_project]

theorem three_project (d : i ≠ a) (e : i ≠ b) (r : a ≠ b)
    (k : ({i,a,b} : Finset V) ⊆ S) (h : Regular S f) :
    mass (project {i,a,b} f) = 2 * ∑ x ∈ shell {i,a,b}, Complex.normSq (f x) := by
  rw [shell_three d e r k (h.project k) (project_symmetric _ _),shell_project]

theorem triple_inner (d : i ≠ a) (e : i ≠ b) (r : a ≠ b)
    (k : ({i,a,b} : Finset V) ⊆ S) (h : Regular S f) :
    3 * ∑ x ∈ shell {i,a,b}, Complex.normSq (project {i,a,b} f (flipAt i x)) =
      ∑ x ∈ shell {i,a,b}, Complex.normSq (f x) := by
  have p := local_mass (h.project k) k (project_symmetric _ _)
    (show i ∈ ({i,a,b} : Finset V) by simp)
  rwa [triple_count d e r,shell_project] at p

assert_kernel_only two_project
assert_kernel_only three_project
assert_kernel_only triple_inner
end
end TetraStereo.Clar.Support
