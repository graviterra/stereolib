import TetraStereo.Combinatorics.HexagonStripThreshold

/-!
# Strict nonbonded distances force alternating interior hands

When the two middle signs of a four-sign window agree, one of four
specific distances between nonbonded sites is at most one. This argument
is insensitive to both terminal completions of the strip.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

variable {L : ℕ} {A X B : ℕ → V}

/-- All nonbonded pairs have distance strictly greater than the bond length. -/
def Strict (L : ℕ) (A X B : ℕ → V) : Prop :=
  ∀ u v : Site L, u ≠ v → ¬ Bond u v → 1 < ‖site A X B u - site A X B v‖

private theorem Bond.close {u v : Site L} (e : Bond u v) :
    u.1.val ≤ v.1.val + 1 ∧ v.1.val ≤ u.1.val + 1 := by
  induction e with
  | ax | bx => exact ⟨by simp,by simp⟩
  | aa i j h | bb i j h =>
    change i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1
    omega
  | rev _ ih => exact ih.symm

private theorem Strict.distant (hs : Strict L A X B) (u v : Site L)
    (h : u.1.val+1 < v.1.val) :
    1 < ‖site A X B u - site A X B v‖^2 := by
  have hne : u ≠ v := by
    intro equality
    subst v
    omega
  have hh := hs u v hne (fun e => (not_le.mpr h) e.close.2)
  nlinarith only [hh, sq_nonneg (‖site A X B u - site A X B v‖ - 1)]

/-- The exact alternatives in a window with equal central signs. -/
theorem Ideal.contact_window (h : Ideal L A X B) (j : ℕ) (hj : j+5 ≤ L)
    (hmid : hand A X (j+1) = hand A X (j+2)) :
    A (j+5) - A j = (1/9:ℝ) • step A (j+2) ∨
    X (j+4) - A j = B (j+1) - X (j+1) ∨
    X (j+1) - A (j+5) = B (j+4) - X (j+4) ∨
    X (j+4) - X (j+1) = step A (j+2) := by
  have hu := h.recurrence j (by omega)
  have hv := h.recurrence (j+1) (by omega)
  have hw := h.recurrence (j+2) (by omega)
  rw [if_pos hmid] at hv
  by_cases hp : hand A X j = hand A X (j+1)
  · by_cases hq : hand A X (j+2) = hand A X (j+3)
    · exact Or.inl (h.four_advance j hj hp hmid hq)
    rw [if_pos hp] at hu
    rw [if_neg hq] at hw
    refine Or.inr (Or.inl ?_)
    rw [h.middle (j+3) (by omega), h.middle j (by omega),
      ← h.offset (by omega) (j+1) (by omega)]
    unfold step at hu hv hw ⊢
    linear_combination (norm := module) (3/2:ℝ) • hu + (3/2:ℝ) • hv - (1/2:ℝ) • hw
  · rw [if_neg hp] at hu
    refine Or.inr (Or.inr ?_)
    by_cases hq : hand A X (j+2) = hand A X (j+3)
    · rw [if_pos hq] at hw
      left
      rw [h.middle (j+3) (by omega), h.middle j (by omega),
        ← h.offset (by omega) (j+4) (by omega)]
      unfold step at hu hv hw ⊢
      linear_combination (norm := module)
        -(1/2:ℝ) • hu - (3/2:ℝ) • hv - (3/2:ℝ) • hw
    · rw [if_neg hq] at hw
      right
      rw [h.middle (j+3) (by omega), h.middle j (by omega)]
      unfold step at hu hv hw ⊢
      linear_combination (norm := module)
        (1/2:ℝ) • hu + (3/2:ℝ) • hv - (1/2:ℝ) • hw

/-- Strict spacing forces the middle pair of every four-sign window
to have opposite signs. -/
theorem Ideal.strict_turn (h : Ideal L A X B) (hs : Strict L A X B)
    (j : ℕ) (hj : j+5 ≤ L) :
    hand A X (j+1) ≠ hand A X (j+2) := by
  intro eq
  let p (i : ℕ) (d : Fin 3) (hb : i ≤ L) : Site L := (⟨i,by omega⟩,d)
  rcases h.contact_window j hj eq with hA|hB|hC|hD
  · have gap : 1 < ‖A j - A (j+5)‖^2 :=
      hs.distant (p j 0 (by omega)) (p (j+5) 0 hj) (by change j+1 < j+5; omega)
    rw [norm_sub_rev, hA, norm_smul, mul_pow,
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/9)] at gap
    have hu : ‖step A (j+2)‖^2 = 1 := h.first.bond _ (by omega)
    linarith only [gap, hu]
  · have gap : 1 < ‖A j - X (j+4)‖^2 :=
      hs.distant (p j 0 (by omega)) (p (j+4) 1 (by omega)) (by change j+1 < j+4; omega)
    rw [norm_sub_rev, hB, h.second.rung _ (by omega)] at gap
    exact lt_irrefl _ gap
  · have gap : 1 < ‖X (j+1) - A (j+5)‖^2 :=
      hs.distant (p (j+1) 1 (by omega)) (p (j+5) 0 hj) (by change j+1+1 < j+5; omega)
    rw [hC, h.second.rung _ (by omega)] at gap
    exact lt_irrefl _ gap
  · have gap : 1 < ‖X (j+1) - X (j+4)‖^2 :=
      hs.distant (p (j+1) 1 (by omega)) (p (j+4) 1 (by omega))
        (by change j+1+1 < j+4; omega)
    rw [norm_sub_rev, hD, step, h.first.bond _ (by omega)] at gap
    exact lt_irrefl _ gap

assert_kernel_only Ideal.contact_window
assert_kernel_only Ideal.strict_turn

end TetraStereo.Combinatorics.HexagonStrip
