import TetraStereo.Combinatorics.UniversalMolClarSixMasterWeight

/-! # Complex phase retrieval with 4d−6 rank-one readings in every binary weight at least three
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {d : ℕ}

theorem dimension (h : 3 ≤ alpha (d-1)) : 4 ≤ d := by
  have u := alpha_le (d-1)
  omega

theorem moments (h : 3 ≤ alpha (d-1)) : HasMoments d (4*d-6) := by
  have p := dimension h
  obtain ⟨S,w⟩ := robust h
  have t := w.moments (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at t

theorem rank_one (h : 3 ≤ alpha (d-1)) :
    ∃ V : Fin (4*d-6) → Fin d → ℂ, ∀ x y : Fin d → ℂ,
    (∀ i, Complex.normSq (∑ j, conj (V i j) * x j) =
      Complex.normSq (∑ j, conj (V i j) * y j)) →
      ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y := by
  obtain ⟨Z,_,p⟩ := moments h
  exact ⟨fun i => moment d (Z i),p⟩

theorem eight : HasMoments 8 26 := moments (d := 8) (by decide)
theorem twelve : HasMoments 12 42 := moments (d := 12) (by decide)
theorem fourteen : HasMoments 14 50 := moments (d := 14) (by decide)
theorem fifteen : HasMoments 15 54 := moments (d := 15) (by decide)
theorem sixteen : HasMoments 16 58 := moments (d := 16) (by decide)

assert_kernel_only moments
assert_kernel_only rank_one
assert_kernel_only twelve
assert_kernel_only sixteen
end
end TetraStereo.Clar.Six.Master
