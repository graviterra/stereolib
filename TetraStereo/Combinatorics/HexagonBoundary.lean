import TetraStereo.Combinatorics.HexagonStripGap
import TetraStereo.Combinatorics.HexagonEmbedded
import TetraStereo.Combinatorics.HexagonStrictSpacing

/-!
# Two sides of the nonbonded one-bond threshold

On the same strip with the same local tetrahedral conditions, admitting
distances equal to a bond length allows obstructions of arbitrarily high
arity. Excluding equality already forces the central hands to alternate.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

def Beyond (L : ℕ) (ρ : ℝ) (w : ℕ → Bool) : Prop :=
  ∃ A X B, Ideal L A X B ∧ Embedded L A X B ∧
    (∀ i j : Site L, i ≠ j → ¬ Bond i j → ρ < ‖site A X B i - site A X B j‖) ∧
    Matches L A X w

/-- Includes the bare case ρ=0. All positive cutoffs strictly below 1
still admit exactly the same family of counterexamples. -/
theorem below_one {ρ : ℝ} (hr : ρ < 1) (k : ℕ) :
    Passes (lengthFor k) k (Beyond (lengthFor k) ρ) (prescription k) ∧
      ¬ Beyond (lengthFor k) ρ (prescription k) := by
  apply unbounded_projection
  · rintro w ⟨A,X,B,h,hs,hw⟩
    exact ⟨A,X,B,h,h.embedding hs,fun _ _ hn _ => hr.trans_le (h.all_separated hs hn),hw⟩
  · rintro w ⟨A,X,B,h,he,_,hw⟩
    exact ⟨A,X,B,h,fun _ _ hij hj => he.rail_ne (hij.le.trans hj) hj hij.ne,hw⟩

def Alternates (L : ℕ) (w : ℕ → Bool) : Prop :=
  ∀ i, 1 ≤ i → i+4 ≤ L → w i ≠ w (i+1)

theorem Beyond.alternates {L : ℕ} {w : ℕ → Bool} (h : Beyond L 1 w) : Alternates L w := by
  obtain ⟨A,X,B,h,_,hs,hm⟩ := h
  intro i hi hj
  rw [← hm i (by omega), ← hm (i+1) (by omega)]
  have ht := h.strict_turn hs (i-1) (by omega)
  rw [show i-1+1 = i by omega, show i-1+2 = i+1 by omega] at ht
  exact ht

theorem observable_pairs {L : ℕ} {w : ℕ → Bool}
    (h : Passes L 2 (Beyond L 1) w) : Alternates L w := by
  intro i hi hj
  have hsub : ({i,i+1} : Finset ℕ) ⊆ Finset.range (L-1) := by
    intro j hmem
    simp at hmem
    rw [Finset.mem_range]
    omega
  have hc : ({i,i+1} : Finset ℕ).card ≤ 2 := by
    simp
  obtain ⟨v,hv,agree⟩ := h _ hsub hc
  rw [← agree i (by simp), ← agree (i+1) (by simp)]
  exact hv.alternates i hi hj

theorem StrictPlan.sufficient {L : ℕ} {y u : ℕ → V} {t n : V} {w : ℕ → Bool}
    (hl : 5 ≤ L) (p : StrictPlan L y u t n)
    (h : Ideal L (fun i => y i + t) (StrictPlan.middle y u) (fun i => y i - t))
    (hw : Matches L (fun i => y i + t) (StrictPlan.middle y u) w) :
    Beyond L 1 w := by
  obtain ⟨hs,he⟩ := h.of_gaps (by omega) p.adjacent (p.gap hl)
  exact ⟨_,_,_,h,he,hs,hw⟩

assert_kernel_only below_one
assert_kernel_only Beyond.alternates
assert_kernel_only observable_pairs
assert_kernel_only StrictPlan.sufficient

end TetraStereo.Combinatorics.HexagonStrip
