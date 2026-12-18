import TetraStereo.Combinatorics.UniversalMolClarSixEightQuads

/-! # Every quadruple excludes degree-three real planes
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {a b c d e f : ℝ} {s : Finset (Fin 5)}

theorem fours (p : Plane 3 a b c d e f) (m : s ∈ choices 3)
    (h : ∀ i ∈ s, rows a b c d e f i = 0) : False := by
  have list : choices 3 =
      {{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}} := by decide
  rw [list] at m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact quad0123 p (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))
  · exact quad0124 p (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 4 (by decide))
  · exact quad0134 p (h 0 (by decide)) (h 1 (by decide)) (h 3 (by decide)) (h 4 (by decide))
  · exact quad0234 p (h 0 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))
  · exact quad1234 p (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))

assert_kernel_only fours
end
end TetraStereo.Clar.Six.Eight
