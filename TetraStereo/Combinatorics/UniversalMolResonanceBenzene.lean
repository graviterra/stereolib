import TetraStereo.Combinatorics.UniversalMolResonanceSigned
import TetraStereo.Combinatorics.UniversalMolValenceSpinSource

/-!
# Six pairings of the benzene pi system in a common spin space

Number the sites 0 through 5 around the parsed aromatic ring. The
permutations take odd site 2i+1 to even site 2(P i). A para pair has
cyclic separation three. It couples spins across the hexagon without
adding an edge to the source. Only the two Kekulé placements are
literal bond allocations of this input.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzene
open Equiv Signed Valence

def K₁ : Drawing := 1
def K₂ : Drawing := cycle
def C : Drawing := cycle.symm
def D₁ : Drawing := reflections 0
def D₂ : Drawing := reflections 1
def D₃ : Drawing := reflections 2

def para (A : Drawing) : ℕ :=
  ((List.finRange 3).filter fun i =>
    let p := SpinSource.pair i (A i)
    decide (p.2 - p.1 = 3)).length

theorem layout :
    List.map para [K₁,K₂,D₁,D₂,D₃,C] = [0,0,1,1,1,3] ∧
    SpinSource.pairs C = [(1,4),(0,3),(2,5)] := by decide +kernel

theorem ring_only (A : Drawing) :
    SpinSource.Matches "c1ccccc1" A ↔ A = K₁ ∨ A = K₂ := by
  have h : finRotate 3 = K₂ := by
    apply Equiv.ext
    exact (show ∀ i, finRotate 3 i = K₂ i by decide +kernel)
  rw [SpinSource.matches_iff SpinSource.benzene,h]
  rfl

theorem extended :
    ¬ SpinSource.Matches "c1ccccc1" D₁ ∧ ¬ SpinSource.Matches "c1ccccc1" D₂ ∧
    ¬ SpinSource.Matches "c1ccccc1" D₃ ∧ ¬ SpinSource.Matches "c1ccccc1" C := by
  simp only [ring_only]
  decide +kernel

abbrev VectorSpace := Bits → Bits → ℝ

noncomputable def v (A : Drawing) : VectorSpace := amp A

theorem recoupling : v K₁ + v K₂ + v C = v D₁ + v D₂ + v D₃ := by
  funext z w
  have e := positive_identity z w
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at e
  exact e

theorem alternative : v K₁ = v D₁ + v D₂ + v D₃ - v K₂ - v C := by
  rw [← recoupling]
  abel

theorem different_intersections :
    state five signs = v K₁ ∧ v K₁ ≠ 0 ∧
    (∀ z, Rebuild.Shared single (fun _ => 1) z) ∧
    (∀ z, Rebuild.Shared five signs z ↔ ∀ i, z i = z 0) := by
  have e : state single (fun _ => 1) = v K₁ := by
    funext z w
    simp [state,single,v,K₁]
  exact ⟨signed_identity.trans e,e ▸ nonzero,single_shared,five_shared⟩

assert_kernel_only layout
assert_kernel_only ring_only
assert_kernel_only extended
assert_kernel_only recoupling
assert_kernel_only alternative
assert_kernel_only different_intersections
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzene
