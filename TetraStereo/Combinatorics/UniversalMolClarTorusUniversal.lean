import TetraStereo.Combinatorics.UniversalMolClarTorusFamily
import TetraStereo.Combinatorics.UniversalMolClarTorusGeneration
import TetraStereo.Combinatorics.UniversalMolClarTorusTarget
import TetraStereo.Combinatorics.UniversalMolClarTorusCorrelation
import TetraStereo.Combinatorics.UniversalMolClarTorusReal

/-! # Realizing every complex correlation body on a connected solid chain

For 1 ≤ n ≤ 2^h the same 50h-site graph supports a probability table
whose pure total-singlet solutions form an (n−1)-torus and whose mixed
solutions realize the entire n-by-n complex elliptope. The torus,
orthogonality, extreme ranks and mixture threshold refer to that same
physical table. The theorem family supplies the graph data independently.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open scoped Matrix ComplexOrder

theorem universal (h n : ℕ) (p : 0 < n) (le : n ≤ 2^h) :
    ∃ w : Label h → ℂ, count w = n ∧ UniformOn w ∧
    Support.Drawn (edge h) (vector (superpose w)) ∧
    energy (vector (superpose w)) = 1 ∧
    (∀ M ∈ mixed w, Quantum.Spectral.State M) ∧
    Nonempty ((Fin (n-1) → Phase) ≃ₜ pureSet w) ∧
    Nat.card (realFiber w) = 2^(n-1) ∧
    (∃ f : Fin n → State h → ℂ, Compatible w f) ∧
    (∀ k (f : Fin k → State h → ℂ), Compatible w f → k ≤ n) ∧
    (∃ F : Square n →ₗ[ℂ] Matrix (State h) (State h) ℂ,
      Set.BijOn F (elliptope n) (mixed w) ∧ (∀ A, (F A).rank = A.rank) ∧
      ∃ g : elliptope n ≃ₜ mixed w, ∀ A, (g A).val = F A.val) ∧
    (∀ r : ℕ, 0 < r → ((∃ M ∈ (mixed w).extremePoints ℝ, M.rank = r) ↔ r^2 ≤ n)) ∧
    (∀ r : ℕ, convexHull ℝ (boundedMixed w r) = mixed w ↔ n < (r+1)^2) ∧
    (convexHull ℝ (pureSet w) = mixed w ↔ n ≤ 3) := by
  obtain ⟨t⟩ : Nonempty (Fin n ↪ Label h) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin,label_count])
  let w := selected t
  have c : count w = n := selected_count t p
  have u : UniformOn w := selected_uniform t p
  have z := normalized (by rwa [c] : 0 < count w) u
  let e : Fin n ≃ Active w := (Fintype.equivFinOfCardEq c).symm
  let a := e ⟨0,p⟩
  refine ⟨w,c,u,?_,z,fun _ m => valid_state z m,⟨sparseTorus a c⟩,?_,
    ⟨_,fourier_frame e u⟩,fun _ _ m => (frame_bound m).trans_eq c,
    ⟨transmit e,transmit_onto e,transmit_rank e,elliptopeEquiv e,fun _ => rfl⟩,?_,?_,?_⟩
  · rw [← prepare_pure]
    exact prepare_member _
  · rw [active_real_count a,c]
  · intro r b
    rw [extreme_spectrum b,c]
  · intro r
    rw [generation,c]
  rw [pure_hull,c]

assert_kernel_only universal
end
end TetraStereo.Clar.Torus
