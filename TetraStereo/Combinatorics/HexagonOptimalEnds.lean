import Mathlib.Tactic.LinearCombination
import TetraStereo.Combinatorics.HexagonStrictSpacing

/-!
# Sharp spacing three rungs from a bent end

The two signs of the rail offset are interchangeable. Negating both
offsets and reversing their roles gives the same estimate at the other
end. The limiting case joins an outer rail to a middle site.
-/

namespace TetraStereo.Combinatorics.HexagonStrip.StrictPlan

open scoped InnerProductSpace

variable {L : ℕ} {y u : ℕ → V} {n t : V}

private theorem bent_span {p q P Q : V}
    (hp : ‖p‖^2 = 1) (hq : ‖q‖^2 = 1) (hpq : ⟪p,q⟫_ℝ = 1/3)
    (hpt : ⟪p,t⟫_ℝ = 0) (hqt : ⟪q,t⟫_ℝ = 0) (ht : ‖t‖^2 = 2/3)
    (hnp : ⟪n,p⟫_ℝ = 1) (hnq : ⟪n,q⟫_ℝ = 1) (hnt : ⟪n,t⟫_ℝ = 0)
    (hn : ‖n‖^2 = 3/2)
    (hP : P = t ∨ P = -t ∨ ⟪n,P⟫_ℝ = -4/9)
    (hQ : Q = t ∨ Q = -t ∨ Q = (1/2:ℝ) • (q-p)) :
    8/3 ≤ ‖(5/3:ℝ) • p + Q - P‖^2 := by
  have hQn : ⟪n,Q⟫_ℝ = 0 := by
    rcases hQ with rfl|rfl|rfl <;>
      simp only [inner_neg_right,real_inner_smul_right,inner_sub_right,hnt,hnq,hnp] <;>
      norm_num
  rcases (or_assoc.symm.mp hP) with hrail|hmiddle
  · have pa : ⟪p,P⟫_ℝ = 0 := by
      rcases hrail with rfl|rfl <;> simp [hpt]
    have pb : ⟪q,P⟫_ℝ = 0 := by
      rcases hrail with rfl|rfl <;> simp [hqt]
    have pc : ‖P‖^2 = 2/3 := by
      rcases hrail with rfl|rfl <;> simp [ht]
    rcases or_assoc.symm.mp hQ with hrail'|rfl
    · have qa : ⟪p,Q⟫_ℝ = 0 := by
        rcases hrail' with rfl|rfl <;> simp [hpt]
      rw [show (5/3:ℝ) • p + Q - P = (5/3:ℝ) • p + (Q-P) by module,
        norm_add_sq_real, real_inner_smul_left, inner_sub_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, hp, qa, pa]
      linarith only [sq_nonneg ‖Q-P‖]
    · rw [show (5/3:ℝ) • p + (1/2:ℝ) • (q-p) =
        (7/6:ℝ) • p + (1/2:ℝ) • q by module]
      simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, inner_add_left, real_inner_smul_left,
        real_inner_smul_right, hp, hq, pc, hpq, pa, pb]
      norm_num
  · let v := (5/3:ℝ) • p + Q - P
    have hv : ⟪n,v⟫_ℝ = 19/9 := by
      unfold v
      rw [inner_sub_right,inner_add_right,real_inner_smul_right,hnp,hQn,hmiddle]
      norm_num
    have bound := sq_nonneg ‖(4/3:ℝ) • n - v‖
    rw [norm_sub_sq_real, real_inner_smul_left, hv, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hn] at bound
    change 8/3 ≤ ‖v‖^2
    linarith only [bound]

private theorem offset_split (y u : ℕ → V) (t : V) (i : Site L) (k : ℕ)
    (hi : i.1.val = k) :
    atSite y u t i - y k = t ∨ atSite y u t i - y k = -t ∨
      atSite y u t i - y k = (1/2:ℝ) • (u k - u (k+1)) := by
  unfold atSite site middle
  split_ifs <;> simp only [hi]
  · left; module
  · right; right; module
  · right; left; module

theorem bent_left (h : StrictPlan L y u t n) (hl : 5 ≤ L)
    (hb : ⟪n,u 1⟫_ℝ = -1/3 ∧ ⟪n,u 0⟫_ℝ = -11/9 ∧
      u 1 + u 3 = (2/3:ℝ) • u 2 ∧ u 4 = u 2)
    (i j : Site L) (hi : i.1.val = 0) (hj : j.1.val = 3) :
    8/3 ≤ ‖atSite y u t j - atSite y u t i‖^2 := by
  have span : y 3 - y 0 = (5/3:ℝ) • u 2 := by
    rw [h.step 2 (by omega), h.step 1 (by omega), h.step 0 (by omega)]
    linear_combination (norm := module) hb.2.2.1
  rw [show atSite y u t j - atSite y u t i =
      (y 3 - y 0) + (atSite y u t j - y 3) - (atSite y u t i - y 0) by module, span]
  apply bent_span (h.unit 2 (by omega)) (h.unit 3 (by omega)) (h.adj 2 (by omega))
    (h.orth 2 (by omega)) (h.orth 3 (by omega)) h.height
    (h.center 2 (by omega) (by omega)) (h.center 3 (by omega) (by omega)) h.perp h.norm
  · rcases offset_split y u t i 0 hi with ha|ha|ha
    · exact .inl ha
    · exact .inr (.inl ha)
    right; right
    rw [ha,real_inner_smul_right,inner_sub_right,hb.2.1,hb.1]
    norm_num
  · have hj' := offset_split y u t j 3 hj
    rw [show 3+1 = (4:ℕ) by decide, hb.2.2.2] at hj'
    exact hj'

theorem bent_right (h : StrictPlan L y u t n) (hl : 5 ≤ L)
    (hb : ⟪n,u L⟫_ℝ = -1/3 ∧ ⟪n,u (L+1)⟫_ℝ = -11/9 ∧
      u L + u (L-2) = (2/3:ℝ) • u (L-1) ∧ u (L-3) = u (L-1))
    (i j : Site L) (hi : i.1.val = L-3) (hj : j.1.val = L) :
    8/3 ≤ ‖atSite y u t j - atSite y u t i‖^2 := by
  have h₁ : L-1+1 = L := by omega
  have h₂ : L-2+1 = L-1 := by omega
  have h₃ : L-3+1 = L-2 := by omega
  have span : y L - y (L-3) = (5/3:ℝ) • u (L-1) := by
    have a := h.step (L-3) (by omega)
    have b := h.step (L-2) (by omega)
    have c := h.step (L-1) (by omega)
    rw [h₃] at a
    rw [h₂] at b
    rw [h₁] at c
    rw [c,b,a]
    linear_combination (norm := module) hb.2.2.1
  have hpq := h.adj (L-2) (by omega)
  rw [h₂, real_inner_comm] at hpq
  rw [show atSite y u t j - atSite y u t i =
      (y L - y (L-3)) + -(atSite y u t i - y (L-3)) - -(atSite y u t j - y L)
      by module, span]
  apply bent_span (h.unit (L-1) (by omega)) (h.unit (L-2) (by omega)) hpq
    (h.orth _ (by omega)) (h.orth _ (by omega)) h.height
    (h.center _ (by omega) (by omega)) (h.center _ (by omega) (by omega)) h.perp h.norm
  · rcases offset_split y u t j L hj with ha|ha|ha
    · right; left; rw [ha]
    · left; rw [ha,neg_neg]
    right; right
    rw [ha,inner_neg_right,real_inner_smul_right,inner_sub_right,hb.1,hb.2.1]
    norm_num
  · rcases offset_split y u t i (L-3) hi with ha|ha|ha
    · right; left; rw [ha]
    · left; rw [ha,neg_neg]
    right; right
    rw [ha, h₃, hb.2.2.2]
    module

assert_kernel_only bent_left
assert_kernel_only bent_right

end TetraStereo.Combinatorics.HexagonStrip.StrictPlan
