import TetraStereo.Combinatorics.UniversalMolClarSixEightQuadruples

/-! # Every triple excludes degree two and each pair excludes degree one
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {a b c d e f : ℝ} {s : Finset (Fin 5)}

theorem pairs (p : Plane 1 a b c d e f) (m : s ∈ choices 1)
    (h : ∀ i ∈ s, rows a b c d e f i = 0) : False := by
  obtain ⟨rfl,rfl,rfl⟩ := p.small (by decide)
  obtain ⟨rfl,rfl⟩ := p.tiny le_rfl
  have q := (mem_powersetCard.mp m).2
  obtain ⟨i,u⟩ := card_pos.mp (show 0 < s.card from by omega)
  have t := h i u
  apply p.live
  fin_cases i <;> simp [rows] at t <;> simp [t]

theorem triples (p : Plane 2 a b c d e f) (m : s ∈ choices 2)
    (h : ∀ i ∈ s, rows a b c d e f i = 0) : False := by
  obtain ⟨rfl,rfl,rfl⟩ := p.small le_rfl
  have h0 (l : 0 ∈ s) : a - 2*b + d = 0 := by simpa [rows] using h 0 l
  have h1 (l : 1 ∈ s) : a + 2*d = 0 := by simpa [rows] using h 1 l
  have h2 (l : 2 ∈ s) : a - 2*b + 3*d = 0 := by simpa [rows] using h 2 l
  have h3 (l : 3 ∈ s) : a + 3*d = 0 := by simpa [rows] using h 3 l
  have h4 (l : 4 ∈ s) : a + 2*b + 4*d = 0 := by simpa [rows] using h 4 l
  apply p.live
  simp only [and_true,true_and]
  have list : choices 2 =
      {{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},{0,3,4},{1,2,3},{1,2,4},{1,3,4},{2,3,4}} := by decide
  rw [list] at m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨?_,?_,?_⟩ <;> linarith only [h0 (by decide),h1 (by decide),h2 (by decide)]
  · refine ⟨?_,?_,?_⟩ <;> linarith only [h0 (by decide),h1 (by decide),h3 (by decide)]
  · refine ⟨?_,?_,?_⟩ <;> linarith only [h0 (by decide),h1 (by decide),h4 (by decide)]
  · refine ⟨?_,?_,?_⟩ <;> linarith only [h0 (by decide),h2 (by decide),h3 (by decide)]
  · refine ⟨?_,?_,?_⟩ <;> linarith only [h0 (by decide),h2 (by decide),h4 (by decide)]
  · refine ⟨?_,?_,?_⟩ <;> linarith only [h0 (by decide),h3 (by decide),h4 (by decide)]
  · refine ⟨?_,?_,?_⟩ <;> linarith only [h1 (by decide),h2 (by decide),h3 (by decide)]
  · refine ⟨?_,?_,?_⟩ <;> linarith only [h1 (by decide),h2 (by decide),h4 (by decide)]
  · refine ⟨?_,?_,?_⟩ <;> linarith only [h1 (by decide),h3 (by decide),h4 (by decide)]
  · refine ⟨?_,?_,?_⟩ <;> linarith only [h2 (by decide),h3 (by decide),h4 (by decide)]

assert_kernel_only pairs
assert_kernel_only triples
end
end TetraStereo.Clar.Six.Eight
