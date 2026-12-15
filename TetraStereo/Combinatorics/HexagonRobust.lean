import TetraStereo.Combinatorics.HexagonDrift
import TetraStereo.Combinatorics.HexagonProjection

/-!
# A separation contradiction for a disturbed rail

Use the actual first two steps as initial data for an exactly propagated
reference rail. Its two forced sites coincide even if those initial steps
are not themselves ideal. The displacement estimate thus applies directly
to the interval between the two sites, without two prefix errors.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

private def referenceStep (a b : V) (s : ℕ → Bool) : ℕ → V
  | 0 => a
  | 1 => b
  | i+2 => if s i = s (i+1) then
      (2/3:ℝ) • referenceStep a b s (i+1) - referenceStep a b s i
    else referenceStep a b s i

private def integrateSteps (u : ℕ → V) : ℕ → V
  | 0 => 0
  | i+1 => integrateSteps u i + u i

private theorem integrate_step (u : ℕ → V) (i : ℕ) :
    step (integrateSteps u) i = u i := by
  rw [step, integrateSteps]
  module

/-- A direct bound with a free error parameter. The only geometric
input is the local two-step recurrence with additive error at most 15δ. -/
theorem disturbed_interval (k : ℕ) {A X : ℕ → V} {δ : ℝ} (hd : 0 ≤ δ)
    (hm : Matches (lengthFor k) A X (prescription k))
    (hmove : ∀ i, i+2 < lengthFor k →
      ‖step A (i+2) - (if hand A X i = hand A X (i+1)
        then (2/3:ℝ) • step A (i+1) - step A i else step A i)‖ ≤ 15*δ) :
    ‖A (122*(k+2)) - A (10*(k+2))‖ ≤ 9 * (lengthFor k:ℝ)^2 * δ := by
  let s := prescription k
  let v := referenceStep (step A 0) (step A 1) s
  have hv (i : ℕ) (_ : i+2 < lengthFor k) :
      v (i+2) = if s i = s (i+1) then (2/3:ℝ) • v (i+1) - v i else v i := by
    unfold v
    rw [referenceStep]
  have hu (i : ℕ) (hi : i+2 < lengthFor k) :
      ‖step A (i+2) - (if s i = s (i+1)
        then (2/3:ℝ) • step A (i+1) - step A i else step A i)‖ ≤ 15*δ := by
    have h := hmove i hi
    rw [hm i hi.le, hm (i+1) hi] at h
    exact h
  let C := integrateSteps v
  have collision : C (122*(k+2)) = C (10*(k+2)) := by
    apply rail_collision (by omega)
    intro i hi
    simp only [C, integrate_step]
    exact hv i hi
  have hstep (i : ℕ) (hi : i < lengthFor k) :
      ‖step A i - step C i‖ ≤ 17 * i * δ := by
    rw [show step C i = v i from integrate_step v i]
    exact drift hd (by unfold v; rw [referenceStep]) (by unfold v; rw [referenceStep])
      hv hu i hi
  have h := displacement hd hstep (10*(k+2)) (122*(k+2))
    (by omega) (by unfold lengthFor; omega)
  rw [collision, sub_self, sub_zero] at h
  exact h

theorem robust (k : ℕ) {A X : ℕ → V} {δ : ℝ} (hd : 0 ≤ δ)
    (hδ : δ ≤ 1/(12*(lengthFor k : ℝ)^2))
    (hm : Matches (lengthFor k) A X (prescription k))
    (hmove : ∀ i, i+2 < lengthFor k →
      ‖step A (i+2) - (if hand A X i = hand A X (i+1)
        then (2/3:ℝ) • step A (i+1) - step A i else step A i)‖ ≤ 15*δ) :
    ‖A (122*(k+2)) - A (10*(k+2))‖ ≤ 3/4 := by
  have hl : 0 < (lengthFor k : ℝ) := by
    exact_mod_cast (show 0 < lengthFor k by unfold lengthFor; omega)
  have h := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 12) (pow_pos hl 2))).mp hδ
  exact (disturbed_interval k hd hm hmove).trans (by linarith only [h])

assert_kernel_only disturbed_interval
assert_kernel_only robust

end

end TetraStereo.Combinatorics.HexagonStrip
