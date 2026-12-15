import TetraStereo.Combinatorics.HexagonStrictSpacing
import TetraStereo.Combinatorics.HexagonOptimalPlan

/-!
# All long spans except the two bent three-step ends

The bisector has squared length 3/2. An advance of two along this
vector gives squared clearance 8/3 even after the middle-site offsets.
-/

namespace TetraStereo.Combinatorics.HexagonStrip.OptimalPlan

open scoped InnerProductSpace
open StrictPlan

variable {L : ℕ} {y u : ℕ → V} {n t : V}

private theorem bound (h : OptimalPlan L y u t n) {i : ℕ} (hi : 1 ≤ i) (hj : i ≤ L) :
    ⟪n,u i⟫_ℝ ≤ 1 := by
  by_cases he : i = 1
  · rw [he]
    rcases h.leftOpt with hh|hh
    · exact hh.le
    · rw [hh.1]; norm_num
  by_cases he' : i = L
  · rw [he']
    rcases h.rightOpt with hh|hh
    · exact hh.le
    · rw [hh.1]; norm_num
  exact (h.center i (by omega) (by omega)).le

private theorem advance (h : OptimalPlan L y u t n) (hl : 5 ≤ L)
    (i j : ℕ) (hij : i+3 ≤ j) (hj : j ≤ L)
    (hleft : i = 0 → j = 3 → ⟪n,u 1⟫_ℝ = 1)
    (hright : i = L-3 → j = L → ⟪n,u L⟫_ℝ = 1) :
    2 ≤ ⟪n,y j⟫_ℝ - ⟪n,y i⟫_ℝ := by
  have h0 : ⟪n,y 1⟫_ℝ = ⟪n,y 0⟫_ℝ + ⟪n,u 1⟫_ℝ := by
    rw [h.step 0 (by omega),inner_add_right]
  have hL : ⟪n,y L⟫_ℝ = ⟪n,y 1⟫_ℝ + L - 2 + ⟪n,u L⟫_ℝ := by
    have h' := h.step (L-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h'
    rw [h',inner_add_right,h.toStrictPlan.center_line (L-1) (by omega) (by omega),
      Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one]
    ring
  have h₁ : (5:ℝ) ≤ L := by exact_mod_cast hl
  have h₂ : (i:ℝ)+3 ≤ j := by exact_mod_cast hij
  by_cases last : j = L
  · rw [last]
    by_cases first : i = 0
    · rw [first]; linarith only [hL,h0,h.left,h.right,h₁]
    rw [h.toStrictPlan.center_line i (by omega) (by omega)]
    by_cases hs : i = L-3
    · rw [last] at h₂
      linarith only [hL,h₂,hright hs last]
    have hg : (i:ℝ)+4 ≤ L := by exact_mod_cast (show i+4 ≤ L by omega)
    linarith only [hL,hg,h.right]
  rw [h.toStrictPlan.center_line j (by omega) (by omega)]
  by_cases first : i = 0
  · rw [first]
    by_cases hs : j = 3
    · rw [hs,Nat.cast_ofNat]
      linarith only [h0,hleft first hs]
    have hg : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
    linarith only [h0,hg,h.left]
  rw [h.toStrictPlan.center_line i (by omega) (by omega)]
  linarith only [h₂]

theorem interior (h : OptimalPlan L y u t n) (hl : 5 ≤ L) (i j : Site L)
    (hij : i.1.val+3 ≤ j.1.val)
    (hleft : i.1.val = 0 → j.1.val = 3 → ⟪n,u 1⟫_ℝ = 1)
    (hright : i.1.val = L-3 → j.1.val = L → ⟪n,u L⟫_ℝ = 1) :
    8/3 ≤ ‖atSite y u t j - atSite y u t i‖^2 := by
  have a : ⟪n,u i.1.val⟫_ℝ ≤ ⟪n,u (i.1.val+1)⟫_ℝ := by
    by_cases hi : i.1.val = 0
    · rw [hi]; exact h.start
    rw [h.center (i.1.val+1) (by omega) (by omega)]
    exact h.bound (by omega) (by omega)
  have b : ⟪n,u (j.1.val+1)⟫_ℝ ≤ ⟪n,u j.1.val⟫_ℝ := by
    by_cases hj : j.1.val = L
    · rw [hj]; exact h.finish
    rw [h.center j.1.val (by omega) (by omega)]
    exact h.bound (by omega) (by omega)
  have d := h.advance hl i.1.val j.1.val hij (by omega) hleft hright
  apply projected_sq (p:=n) (a:=2) (by norm_num)
    (by rw [h.norm]; norm_num) (by rw [h.norm]; norm_num)
  rw [inner_sub_right]
  rcases site_shift y u t n h.perp i with ha|ha <;>
    rcases site_shift y u t n h.perp j with hb|hb <;> linarith only [d,ha,hb,a,b]

assert_kernel_only interior

end TetraStereo.Combinatorics.HexagonStrip.OptimalPlan
