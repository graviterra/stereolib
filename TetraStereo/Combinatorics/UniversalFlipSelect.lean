import TetraStereo.Combinatorics.UniversalFlipSidePaths
import TetraStereo.Combinatorics.UniversalFlipPolygonBand
import TetraStereo.Combinatorics.UniversalFlipCycleMeter

/-!
# Existence of a polygon from positive rational side intervals

The inputs bound ordinary side lengths. This test accepts equality in
the polygon inequality, so a collinear realization suffices. No vertex
coordinates are supplied. The runtime counts exact arithmetic and list
operations on the given cyclic index list, including invalid inputs.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonStrip HexagonCage.Runtime

variable {n : ℕ}

theorem select_iff (l h : Fin (n+3) → ℝ) (pos : ∀ i, 0 < l i) (ord : ∀ i, l i ≤ h i) :
    (∃ p : Fin (n+3) → V, ∀ i, ‖p i-p (i+1)‖ ∈ Set.Icc (l i) (h i)) ↔
    ∀ i, l i + h i ≤ ∑ j, h j := by
  rw [← band_select l h pos ord]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨sides p,hp,no_long_edge p⟩
  rintro ⟨r,b,c⟩
  have positive (i) := (pos i).trans_le (b i).1
  obtain ⟨p,e⟩ := (positive_iff r positive).mpr (fun i => ⟨positive i,c i⟩)
  subst r
  exact ⟨p,b⟩

variable (l h : Fin (n+3) → ℚ)

theorem selectM_out :
    (selectM (List.finRange (n+3)) l h).out =
      if (boundsM (List.finRange (n+3)) l h).out then
        some ((List.finRange (n+3)).all fun i => decide (l i + h i ≤ ∑ j, h j))
      else none := by
  have sum : (sumM h (List.finRange (n+3))).out = ∑ j, h j := by
    rw [(sumM_spec _ _).1,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp only [selectM,Meter.next,Meter.both,sum]
  rfl

theorem selectM_none :
    (selectM (List.finRange (n+3)) l h).out = none ↔ ¬ Valid l h := by
  simp [selectM_out,boundsM_iff _ l h List.mem_finRange]

theorem selectM_correct (good : Valid l h) :
    (selectM (List.finRange (n+3)) l h).out = some true ↔
    ∃ p : Fin (n+3) → V, ∀ i, ‖p i-p (i+1)‖ ∈ Set.Icc (l i : ℝ) (h i : ℝ) := by
  have pos (i) : (0 : ℝ) < l i := by exact_mod_cast (good i).1
  have ord (i) : (l i : ℝ) ≤ h i := by exact_mod_cast (good i).2
  rw [select_iff _ _ pos ord]
  simp [selectM_out,(boundsM_iff _ l h List.mem_finRange).mpr good]
  norm_cast

theorem selectM_false (good : Valid l h) :
    (selectM (List.finRange (n+3)) l h).out = some false ↔
    ¬ ∃ p : Fin (n+3) → V, ∀ i, ‖p i-p (i+1)‖ ∈ Set.Icc (l i : ℝ) (h i : ℝ) := by
  rw [← selectM_correct l h good]
  simp [selectM_out,(boundsM_iff _ l h List.mem_finRange).mpr good]

theorem selectM_work : (selectM (List.finRange (n+3)) l h).steps = 9*(n+3)+5 := by
  rw [selectM_steps,List.length_finRange]

/-- Exact equality, a rational overshoot, a band straddling equality,
a zero lower bound, and reversed bounds. -/
theorem selectM_boundary :
    let run := fun a b : ℚ => (selectM (List.finRange 3) ![1,1,a] ![1,1,b]).out
    run 2 2 = some true ∧ run (2001/1000) (2001/1000) = some false ∧
    run 2 (2001/1000) = some true ∧ run 0 2 = none ∧ run 2 1 = none := by
  decide +kernel

assert_kernel_only select_iff
assert_kernel_only selectM_out
assert_kernel_only selectM_none
assert_kernel_only selectM_correct
assert_kernel_only selectM_false
assert_kernel_only selectM_work
assert_kernel_only selectM_boundary

end TetraStereo.Combinatorics.Universal.Flip.Cone
