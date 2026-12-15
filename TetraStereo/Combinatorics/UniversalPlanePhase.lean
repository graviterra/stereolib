import TetraStereo.Combinatorics.UniversalPlanePhaseBase

/-!
# Exact hub permissions including both endpoints of every band

In the adjacent case the signed shifts in the first and third
coordinates meet both lower bounds from the necessity argument.
Fill the surplus squared radius with a second coordinate. When it
vanishes the third coordinate still has absolute value below one,
so the hub cannot collide with any point on the two literal lines.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Hub
open HexagonStrip

variable {t l h : ℝ} {a b c : Bool} {q : V}

private theorem uniform_witness (width : 1 ≤ h-l) (pos : 1 < h)
    (x : q 0 = t) (y : q 1 = Real.sqrt (h-1)) (z : q 2 = if a then 1 else -1) :
    (t-1 ≤ q 0 ∧ q 0 ≤ t+1) ∧ (q 1 ≠ 0 ∨ |q 2| < 1) ∧ Band t l h a a a q := by
  refine ⟨by rw [x]; constructor <;> linarith, .inl ?_, ?_⟩
  · rw [y]
    exact (Real.sqrt_pos.mpr (sub_pos.mpr pos)).ne'
  simp only [Band, Set.mem_Icc, tip_dist, x, y, z, Real.sq_sqrt (sub_nonneg.mpr pos.le)]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem alternating_witness (ord : l ≤ h) (ab : a ≠ b) (high : 25/16 ≤ h)
    (x : q 0 = t) (y : q 1 = Real.sqrt (h-25/16)) (z : q 2 = if a then 1/4 else -1/4) :
    (t-1 ≤ q 0 ∧ q 0 ≤ t+1) ∧ (q 1 ≠ 0 ∨ |q 2| < 1) ∧ Band t l h a b a q := by
  refine ⟨by rw [x]; constructor <;> linarith, .inr ?_, ?_⟩
  · rw [z, abs_lt]
    split <;> norm_num
  have atH : AtSq t h a b a q := by
    apply atSq_iff.mpr
    rw [x, y, z, (point_coords t a b a).1, (point_coords t a b a).2.2,
      Real.sq_sqrt (sub_nonneg.mpr high)]
    cases a <;> cases b <;> simp at ab <;> norm_num [threshold, offset]
  rw [Band, atH.1, atH.2.1, atH.2.2]
  exact ⟨⟨ord, le_rfl⟩, ⟨ord, le_rfl⟩, ⟨ord, le_rfl⟩⟩

private theorem adjacent_values {u : ℝ} (ac : a ≠ c)
    (x : q 0 = t + (if a = b then -u/2 else u/2))
    (y : (q 1)^2 = h - (2 + u^2/2))
    (z : q 2 = if b then -u/2 else u/2) :
    ‖q - tip (t-1) a‖^2 = h ∧ ‖q - tip t b‖^2 = h-1+u ∧ ‖q - tip (t+1) c‖^2 = h := by
  simp only [tip_dist, x, y, z]
  cases a <;> cases b <;> cases c <;> simp at ac <;>
    simp <;> refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem adjacent_witness (ord : l ≤ h) (ac : a ≠ c) (high : adjacentCut l h ≤ h)
    (x : q 0 = t + (if a = b then -max (1-(h-l)) 0/2 else max (1-(h-l)) 0/2))
    (y : q 1 = Real.sqrt (h-adjacentCut l h))
    (z : q 2 = if b then -max (1-(h-l)) 0/2 else max (1-(h-l)) 0/2) :
    (t-1 ≤ q 0 ∧ q 0 ≤ t+1) ∧ (q 1 ≠ 0 ∨ |q 2| < 1) ∧ Band t l h a b c q := by
  have p : 0 ≤ max (1-(h-l)) 0 := le_max_right _ _
  have r : max (1-(h-l)) 0 ≤ 1 := max_le (by linarith) zero_le_one
  refine ⟨?_, .inr ?_, ?_⟩
  · rw [x]
    split <;> constructor <;> linarith
  · rw [z, abs_lt]
    split <;> constructor <;> linarith
  have d := adjacent_values ac x (by rw [y, Real.sq_sqrt (sub_nonneg.mpr high)]; rfl) z
  rw [Band, d.1, d.2.1, d.2.2]
  refine ⟨⟨ord, le_rfl⟩, ⟨?_, ?_⟩, ⟨ord, le_rfl⟩⟩
  · linarith only [le_max_left (1-(h-l)) (0 : ℝ)]
  linarith only [r]

theorem witness_spec (t l h : ℝ) (a b c : Bool) (ord : l ≤ h) (ok : Permits l h a b c) :
    let q := witness t l h a b c
    (t-1 ≤ q 0 ∧ q 0 ≤ t+1) ∧ (q 1 ≠ 0 ∨ |q 2| < 1) ∧ Band t l h a b c q := by
  by_cases ac : a = c
  · subst c
    by_cases ab : a = b
    · subst b
      simp only [Permits, if_true] at ok
      refine uniform_witness (t := t) (a := a) (q := witness t l h a a a)
        ok.1 ok.2 ?_ ?_ ?_ <;> simp [witness]
    simp only [Permits, if_true, ab, if_false] at ok
    refine alternating_witness (t := t) (q := witness t l h a b a)
      ord ab ok ?_ ?_ ?_ <;> simp [witness, ab]
  simp only [Permits, ac, if_false] at ok
  refine adjacent_witness (t := t) (b := b) (q := witness t l h a b c)
    ord ac ok ?_ ?_ ?_ <;> simp [witness, ac]

theorem phase_iff (t l h : ℝ) (a b c : Bool) (ord : l ≤ h) :
    (∃ q, Band t l h a b c q ∧ q ≠ tip t b) ↔ Permits l h a b c := by
  constructor
  · rintro ⟨q, hits, ne⟩
    exact permits_of_band hits ne
  intro ok
  obtain ⟨_, off, hits⟩ := witness_spec t l h a b c ord ok
  refine ⟨_, hits, fun e => ?_⟩
  rw [e] at off
  change (0 : ℝ) ≠ 0 ∨ |(if b then 1 else -1 : ℝ)| < 1 at off
  cases b <;> norm_num at off

assert_kernel_only witness_spec
assert_kernel_only phase_iff

end TetraStereo.Combinatorics.UniversalStereo.Plane.Hub
