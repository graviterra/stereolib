import TetraStereo.Combinatorics.HexagonCutoff
import TetraStereo.Combinatorics.HexagonOptimalSpan
import TetraStereo.Combinatorics.HexagonOptimalEnds
import TetraStereo.Combinatorics.HexagonOptimalWalk
import TetraStereo.Combinatorics.HexagonOptimalGap

/-!
# Complete upper clearance interval for the recorded orientations

Every word admitting a realization with nonbonded distances strictly
above 1 admits one meeting the universal upper bound √(8/3). This is
a statement about the existence of another placement with the same
hands. It does not assert that all placements have large clearance.
-/
namespace TetraStereo.Combinatorics.HexagonStrip

open StrictPlan
open scoped InnerProductSpace

variable {L : ℕ} {y u : ℕ → V} {n t : V}

theorem OptimalPlan.every_gap (h : OptimalPlan L y u t n) (hl : 5 ≤ L) (i j : Site L)
    (hij : i.1.val+2 ≤ j.1.val) :
    8/3 ≤ ‖atSite y u t j - atSite y u t i‖^2 := by
  rcases eq_or_lt_of_le hij with e|e
  · exact h.toStrictPlan.gap_two_sq i j e
  by_cases a : i.1.val = 0 ∧ j.1.val = 3
  · rcases h.leftOpt with b|b
    · exact h.interior hl i j e (fun _ _ => b) (by intros; omega)
    exact h.toStrictPlan.bent_left hl b i j a.1 a.2
  by_cases c : i.1.val = L-3 ∧ j.1.val = L
  · rcases h.rightOpt with d|d
    · exact h.interior hl i j e (by intros; omega) (fun _ _ => d)
    exact h.toStrictPlan.bent_right hl d i j c.1 c.2
  exact h.interior hl i j e (by intros; omega) (by intros; omega)

/-- Inclusive lower bound s on squared distances of distinct nonbonded pairs. -/
def FloorSq (L : ℕ) (s : ℝ) (w : ℕ → Bool) : Prop :=
  ∃ A X B, Ideal L A X B ∧ Embedded L A X B ∧
    (∀ i j : Site L, i ≠ j → ¬ Bond i j → s ≤ ‖site A X B i - site A X B j‖^2) ∧
    Matches L A X w

theorem maximal_spacing {w : ℕ → Bool} (hl : 5 ≤ L) (ha : Alternates L w) :
    FloorSq L (8/3) w := by
  obtain ⟨y,u,t,n,h,ideal,hw⟩ := optimal_plan hl ha
  have h₁ := h.toStrictPlan
  have he := (ideal.of_gaps (by omega) h₁.adjacent (h₁.gap hl)).2
  have hg := ideal.optimal_gaps (by omega) h₁.adjacent_sq (h.every_gap hl)
  exact ⟨_,_,_,ideal,he,hg,hw⟩

theorem FloorSq.ceiling {s : ℝ} {w : ℕ → Bool} (h : FloorSq L s w) : s ≤ 8/3 := by
  obtain ⟨A,X,B,h,_,hsep,_⟩ := h
  obtain ⟨i,j,hn,hb,hd⟩ := h.ceiling
  exact (hsep i j hn hb).trans_eq hd

theorem floor_iff {s : ℝ} (hl : 5 ≤ L) (hs : 1 < s) (w : ℕ → Bool) :
    FloorSq L s w ↔ s ≤ 8/3 ∧ Alternates L w := by
  constructor
  · intro hf
    refine ⟨hf.ceiling,?_⟩
    obtain ⟨A,X,B,h,he,hsep,hw⟩ := hf
    apply (strict_iff hl w).mp
    refine ⟨A,X,B,h,he,?_,hw⟩
    intro i j hn hb
    nlinarith only [hs,hsep i j hn hb,norm_nonneg (site A X B i - site A X B j)]
  · rintro ⟨hu,ha⟩
    obtain ⟨A,X,B,h,he,hsep,hw⟩ := maximal_spacing hl ha
    exact ⟨A,X,B,h,he,fun i j hn hb => hu.trans (hsep i j hn hb),hw⟩

theorem above_iff {ρ : ℝ} (hl : 5 ≤ L) (hr : 1 ≤ ρ) (w : ℕ → Bool) :
    Beyond L ρ w ↔ ρ^2 < 8/3 ∧ Alternates L w := by
  constructor
  · rintro ⟨A,X,B,h,he,hsep,hw⟩
    obtain ⟨i,j,hn,hb,hd⟩ := h.ceiling
    have ha : Beyond L 1 w :=
      ⟨A,X,B,h,he,fun p q hne hnb => hr.trans_lt (hsep p q hne hnb),hw⟩
    exact ⟨(pow_lt_pow_left₀ (hsep i j hn hb) (by linarith only [hr]) (by decide : 2 ≠ 0)).trans_eq hd,
      ha.alternates⟩
  · rintro ⟨hu,ha⟩
    obtain ⟨A,X,B,h,he,hsep,hw⟩ := maximal_spacing hl ha
    refine ⟨A,X,B,h,he,?_,hw⟩
    intro i j hn hb
    by_contra! hle
    exact (not_le.mpr (hu.trans_le (hsep i j hn hb))) (pow_le_pow_left₀ (norm_nonneg _) hle 2)

theorem floor_eight {s : ℝ} (hl : 5 ≤ L) (hs : 1 < s) (ht : s ≤ 8/3) :
    Nat.card (Recorded L (FloorSq L s)) = 8 := by
  apply card_of_alternation hl
  intro v
  exact (floor_iff hl hs v).trans (and_iff_right ht)

theorem below_floor {s : ℝ} (hs : s ≤ 1) (k : ℕ) :
    Passes (lengthFor k) k (FloorSq (lengthFor k) s) (prescription k) ∧
      ¬ FloorSq (lengthFor k) s (prescription k) := by
  apply unbounded_projection
  · rintro w ⟨A,X,B,h,sep,hw⟩
    refine ⟨A,X,B,h,h.embedding sep,?_,hw⟩
    intro i j hn _
    nlinarith only [hs,h.all_separated sep hn]
  · rintro w ⟨A,X,B,h,he,_,hw⟩
    exact ⟨A,X,B,h,fun _ _ hij hj => he.rail_ne (hij.le.trans hj) hj hij.ne,hw⟩

assert_kernel_only OptimalPlan.every_gap
assert_kernel_only maximal_spacing
assert_kernel_only FloorSq.ceiling
assert_kernel_only floor_iff
assert_kernel_only above_iff
assert_kernel_only floor_eight
assert_kernel_only below_floor

end TetraStereo.Combinatorics.HexagonStrip
