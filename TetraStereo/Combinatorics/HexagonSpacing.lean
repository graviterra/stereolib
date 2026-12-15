import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TetraStereo.KernelOnly

/-!
# Separation of a strip on four successive directions

The word has a virtual step at index 0 and another at L+1. Its first
physical step has index 1. Consecutive letters differ by one and no
eleven-letter window contains both extremes. These conditions suffice
for unit separation between all sites on different rungs. The proof
uses only scalar products, so the ambient dimension is unrestricted.
-/

namespace TetraStereo.Combinatorics.HexagonSpacing

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Consecutive lower bounds telescope with one endpoint correction. -/
theorem advance {Y D : ℕ → ℝ} {i j : ℕ} {K : ℝ} (hij : i ≤ j)
    (hY : ∀ r, i ≤ r → r < j → Y (r+1) = Y r + D (r+1))
    (hD : ∀ r, i ≤ r → r < j → K ≤ D r + D (r+1)) :
    K * ((j : ℝ) - i) + D j - D i ≤ 2 * (Y j - Y i) := by
  induction j, hij using Nat.le_induction with
  | base => linarith
  | succ r hr ih =>
    have a := ih (fun s hs ht => hY s hs (by omega))
      (fun s hs ht => hD s hs (by omega))
    rw [Nat.cast_succ]
    linarith only [a, hY r hr (by omega), hD r hr (by omega)]

private theorem projected {y u v t p : E}
    (ht : ⟪v,t⟫_ℝ = 0)
    (hp : p = y + t ∨ p = y - t ∨ p = y + (1/2 : ℝ) • u) :
    ⟪v,p⟫_ℝ - ⟪v,y⟫_ℝ = 0 ∨
    ⟪v,p⟫_ℝ - ⟪v,y⟫_ℝ = ⟪v,u⟫_ℝ / 2 := by
  rcases hp with rfl | rfl | rfl
  · left
    rw [inner_add_right, ht]
    ring
  · left
    rw [inner_sub_right, ht]
    ring
  · right
    rw [inner_add_right, real_inner_smul_right]
    ring

private theorem norm_bound {p q v : E} {s : ℝ}
    (hs : 0 < s) (hn : ⟪v,v⟫_ℝ ≤ s^2)
    (h : s ≤ ⟪v,q⟫_ℝ - ⟪v,p⟫_ℝ) : 1 ≤ ‖p - q‖ := by
  rw [← inner_sub_right] at h
  rw [real_inner_self_eq_norm_sq] at hn
  have hvs : ‖v‖ ≤ s := by nlinarith only [hs,hn]
  have hsq : s ≤ s * ‖q - p‖ :=
    (h.trans (real_inner_le_norm v (q - p))).trans
      (mul_le_mul_of_nonneg_right hvs (norm_nonneg _))
  rw [norm_sub_rev]
  exact (mul_le_mul_iff_right₀ hs).mp (by simpa using hsq : s*1 ≤ s*‖q-p‖)

variable {L : ℕ} {w : ℕ → ℕ} {dir y : ℕ → E} {t : E}

private theorem close_two {V D : ℕ → ℝ} {P Q : ℝ} {i j : ℕ}
    (hij : i + 2 ≤ j)
    (hY : ∀ r, i ≤ r → r < j → V (r+1) = V r + D (r+1))
    (hpair : ∀ r, i ≤ r → r ≤ j → D r + D (r+1) = 4/3)
    (hd : ∀ r, i ≤ r → r ≤ j+1 → 1/3 ≤ D r ∧ D r ≤ 1)
    (hp : P - V i = 0 ∨ P - V i = (D i - D (i+1))/2)
    (hq : Q - V j = 0 ∨ Q - V j = (D j - D (j+1))/2) :
    1 ≤ Q - P := by
  have a := hd i le_rfl (by omega)
  have b := hd j (by omega) (by omega)
  have hp' : P - V i ≤ 1/3 := by
    rcases hp with hp | hp <;> linarith only [hp, a.2, (hd (i+1) (by omega) (by omega)).1]
  have hq' : -(1/3) ≤ Q - V j := by
    rcases hq with hq | hq <;> linarith only [hq, b.1, (hd (j+1) (by omega) (by omega)).2]
  have bound := advance (K := 4/3) (by omega : i ≤ j) hY
    (fun r hr hj => (hpair r hr hj.le).ge)
  by_cases h : j = i + 2
  · subst j
    have e : D (i+2) = D i := by
      linarith only [hpair i le_rfl (by omega), hpair (i+1) (by omega) (by omega)]
    have gap : V (i+2) - V i = 4/3 := by
      linarith only [hY i le_rfl (by omega), hY (i+1) (by omega) (by omega),
        hpair (i+1) (by omega) (by omega)]
    rcases hp with hp | hp
    · linarith only [gap, hp, hq']
    rcases hq with hq | hq
    · linarith only [gap, hq, hp']
    linarith only [gap, hp, hq, e, hpair i le_rfl (by omega),
      hpair (i+2) (by omega) le_rfl]
  · have h3 : (i : ℝ) + 3 ≤ j := by exact_mod_cast (show i+3 ≤ j by omega)
    linarith only [hp', hq', bound, h3, a.2, b.1]

private theorem distant {V D : ℕ → ℝ} {P Q : ℝ} {i j : ℕ}
    (hij : i + 10 ≤ j)
    (hY : ∀ r, i ≤ r → r < j → V (r+1) = V r + D (r+1))
    (hpair : ∀ r, i ≤ r → r < j → 8/9 ≤ D r + D (r+1))
    (hd : ∀ r, i ≤ r → r ≤ j+1 → -(4/9) ≤ D r ∧ D r ≤ 4/3)
    (hp : P - V i = 0 ∨ P - V i = (D i - D (i+1))/2)
    (hq : Q - V j = 0 ∨ Q - V j = (D j - D (j+1))/2) :
    16/9 ≤ Q - P := by
  have a := hd i le_rfl (by omega)
  have b := hd j (by omega) (by omega)
  have hp' : P - V i ≤ 8/9 := by
    rcases hp with hp | hp <;> linarith only [hp, a.2, (hd (i+1) (by omega) (by omega)).1]
  have hq' : -(8/9) ≤ Q - V j := by
    rcases hq with hq | hq <;> linarith only [hq, b.1, (hd (j+1) (by omega) (by omega)).2]
  have bound := advance (by omega : i ≤ j) hY hpair
  have h10 : (i : ℝ) + 10 ≤ j := by exact_mod_cast hij
  linarith only [hp', hq', bound, h10, a.2, b.1]


private theorem middle {i j : ℕ} (hj : j ≤ L) (hspan : j ≤ i+9)
    (hw : ∀ r, r ≤ L+1 → w r < 4)
    (hmiss : ∀ r s, r ≤ L+1 → s ≤ L+1 → r ≤ s+10 → s ≤ r+10 → w r=0 → w s≠3) :
    ∃ k : ℕ, k < 4 ∧ ∀ r, i ≤ r → r ≤ j+1 → w r ≤ k+1 ∧ k ≤ w r + 1 := by
  by_cases h : ∃ r, i ≤ r ∧ r ≤ j+1 ∧ w r = 0
  · obtain ⟨r, hri, hrj, hr⟩ := h
    refine ⟨1, by decide, ?_⟩
    intro s hsi hsj
    have := hmiss r s (by omega) (by omega) (by omega) (by omega) hr
    have hs := hw s (by omega)
    omega
  · refine ⟨2, by decide, ?_⟩
    intro s hsi hsj
    have : w s ≠ 0 := fun hs => h ⟨s,hsi,hsj,hs⟩
    have hs := hw s (by omega)
    omega

/-- All pairs of carbon sites from different rungs are at least one bond
length apart. The two rail offsets are orthogonal to all four directions. -/
theorem separated
    (ht : ∀ i < 4, ⟪dir i,t⟫_ℝ = 0)
    (hdir : ∀ i < 4, ∀ j < 4, ⟪dir i,dir j⟫_ℝ =
      (if i=j then 1 else if i+1=j ∨ j+1=i then 1/3 else
        if i+2=j ∨ j+2=i then -7/9 else -23/27))
    (hy : ∀ i < L, y (i+1) = y i + dir (w (i+1)))
    (hw : ∀ i, i ≤ L+1 → w i < 4)
    (hadj : ∀ i, i ≤ L → w i + 1 = w (i+1) ∨ w (i+1) + 1 = w i)
    (hmiss : ∀ i j, i ≤ L+1 → j ≤ L+1 → i ≤ j+10 → j ≤ i+10 → w i = 0 → w j ≠ 3)
    (i j : ℕ) (hij : i < j) (hj : j ≤ L) (p q : E)
    (hp : p = y i + t ∨ p = y i - t ∨
      p = y i + (1/2:ℝ) • (dir (w i) - dir (w (i+1))))
    (hq : q = y j + t ∨ q = y j - t ∨
      q = y j + (1/2:ℝ) • (dir (w j) - dir (w (j+1)))) : 1 ≤ ‖p - q‖ := by
  have step (v : E) (r : ℕ) (_ : i ≤ r) (hr : r < j) :
      ⟪v,y (r+1)⟫_ℝ = ⟪v,y r⟫_ℝ + ⟪v,dir (w (r+1))⟫_ℝ := by
    rw [hy r (by omega), inner_add_right]
  have unit (k : ℕ) (hk : k < 4) : ⟪dir k,dir k⟫_ℝ ≤ (1:ℝ)^2 := by
    rw [hdir k hk k hk]; norm_num
  have adjacent (r : ℕ) (hr : r ≤ L) :
      ⟪dir (w r), dir (w (r+1))⟫_ℝ = 1/3 := by
    have hr' := hadj r hr
    rw [hdir _ (hw r (by omega)) _ (hw (r+1) (by omega)),
      if_neg (show w r ≠ w (r+1) by omega), if_pos hr']
  by_cases h1 : j = i + 1
  · subst j
    let v := dir (w (i+1))
    have hk := hw (i+1) (by omega)
    have hp' := projected (ht _ hk) hp
    have hq' := projected (ht _ hk) hq
    have he : ⟪v,v⟫_ℝ = 1 := by
      unfold v
      rw [hdir _ hk _ hk, if_pos rfl]
    rw [inner_sub_right, real_inner_comm (dir (w i)), adjacent i (by omega), he] at hp'
    rw [inner_sub_right, he, adjacent (i+1) hj] at hq'
    apply norm_bound (by norm_num : (0:ℝ)<1) (unit _ hk)
    have hy' := step v i le_rfl (by omega)
    unfold v at he hy'
    rcases hp' with hp'|hp' <;> rcases hq' with hq'|hq' <;>
      linarith only [hp',hq',he,hy']
  by_cases h2 : j ≤ i + 9
  · obtain ⟨k, hk, hmid⟩ := middle hj h2 hw hmiss
    let D (r : ℕ) := ⟪dir k,dir (w r)⟫_ℝ
    have hd (r : ℕ) (hri : i ≤ r) (hrj : r ≤ j+1) :
        D r = (if k = w r then 1 else 1/3) := by
      have h := hmid r hri hrj
      unfold D
      rw [hdir _ hk _ (hw r (by omega))]
      by_cases hkr : k = w r
      · rw [if_pos hkr, if_pos hkr]
      rw [if_neg hkr, if_neg hkr, if_pos (show k+1=w r ∨ w r+1=k by omega)]
    have hp' := projected (ht _ hk) hp
    have hq' := projected (ht _ hk) hq
    rw [inner_sub_right] at hp' hq'
    apply norm_bound (by norm_num : (0:ℝ)<1) (unit _ hk)
    apply close_two (V := fun r => ⟪dir k,y r⟫_ℝ) (D := D)
      (show i+2 ≤ j by omega) (step (dir k)) _ _ hp' hq'
    · intro r hri hrj
      have ha := hadj r (by omega)
      have b := hmid r hri (by omega)
      have c := hmid (r+1) (by omega) (by omega)
      rw [hd r hri (by omega), hd (r+1) (by omega) (by omega)]
      split_ifs <;> first | omega | norm_num
    · intro r hri hrj
      rw [hd r hri hrj]
      split_ifs <;> norm_num
  · let v := dir 1 + dir 2
    have hvt : ⟪v,t⟫_ℝ = 0 := by
      unfold v
      rw [inner_add_left, ht 1 (by decide), ht 2 (by decide), add_zero]
    have hvv : ⟪v,v⟫_ℝ ≤ (16/9:ℝ)^2 := by
      unfold v
      rw [inner_add_left, inner_add_right, inner_add_right]
      rw [hdir 1 (by decide) 1 (by decide), hdir 1 (by decide) 2 (by decide),
        hdir 2 (by decide) 1 (by decide), hdir 2 (by decide) 2 (by decide)]
      norm_num
    let D (r : ℕ) := ⟪v,dir (w r)⟫_ℝ
    have hd (r : ℕ) (hr : r ≤ j+1) :
        D r = (if w r = 0 ∨ w r = 3 then -(4/9) else 4/3) := by
      have hk := hw r (by omega)
      unfold D v
      rw [inner_add_left, hdir 1 (by decide) _ hk, hdir 2 (by decide) _ hk]
      rcases (show w r = 0 ∨ w r = 1 ∨ w r = 2 ∨ w r = 3 by omega)
        with h|h|h|h <;> rw [h] <;> norm_num
    have hp' := projected hvt hp
    have hq' := projected hvt hq
    rw [inner_sub_right] at hp' hq'
    apply norm_bound (by norm_num : (0:ℝ)<16/9) hvv
    apply distant (V := fun r => ⟪v,y r⟫_ℝ) (D := D)
      (show i+10 ≤ j by omega) (step v) _ _ hp' hq'
    · intro r _ hrj
      have ha := hadj r (by omega)
      rw [hd r (by omega), hd (r+1) (by omega)]
      split_ifs <;> first | omega | norm_num
    · intro r _ hrj
      rw [hd r hrj]
      split_ifs <;> norm_num

assert_kernel_only advance
assert_kernel_only separated

end TetraStereo.Combinatorics.HexagonSpacing
