import TetraStereo.Combinatorics.HexagonRealizeStrictData

/-!
# Alternating interior hands give a four-direction walk

Symbols 1 and 2 alternate through the interior. The two end hands can be
chosen independently, using symbol 0 or 3 to continue an end turn. Only
the two virtual directions can then leave this four-symbol alphabet.
-/

namespace TetraStereo.Combinatorics.HexagonStrip.StrictWalk

noncomputable section

open scoped InnerProductSpace
open Four

variable {L : ℕ} {w : ℕ → Bool}

def before (b : Bool) := if b then 1 else 2
def after (b : Bool) := if b then 2 else 1

def code (L : ℕ) (w : ℕ → Bool) (i : ℕ) : ℕ :=
  if i = 1 then
    if w 0 then before (w 1) - 1 else before (w 1) + 1
  else if i = L then
    if w (L-2) then after (w (L-3)) + 1 else after (w (L-3)) - 1
  else if i = 2 then before (w 1)
  else after (w (i-2))

theorem code_lt (L : ℕ) (w : ℕ → Bool) (i : ℕ) : code L w i < 4 := by
  unfold code before after
  split_ifs <;> omega

private theorem code_center {i : ℕ} (hi : 2 ≤ i) (hj : i < L) :
    code L w i = 1 ∨ code L w i = 2 := by
  unfold code before after
  split_ifs <;> omega

theorem code_turn (hL : 5 ≤ L)
    (h : ∀ i, 1 ≤ i → i+4 ≤ L → w i ≠ w (i+1))
    (i : ℕ) (hi : i+2 ≤ L) :
    (code L w (i+1) + 1 = code L w (i+2) ∨ code L w (i+2) + 1 = code L w (i+1)) ∧
    decide (code L w (i+1) < code L w (i+2)) = w i := by
  by_cases h0 : i = 0
  · subst i
    have c1 : code L w 1 = (if w 0 then before (w 1) - 1 else before (w 1) + 1) := by
      simp [code]
    have c2 : code L w 2 = before (w 1) := by
      simp [code, show 2 ≠ L by omega]
    rw [c1,c2]
    cases w 0 <;> cases w 1 <;> decide
  by_cases last : i+2 = L
  · subst L
    have c1 : code (i+2) w (i+1) = after (w (i-1)) := by
      rw [code, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show i+1-2 = i-1 by omega]
    have c2 : code (i+2) w (i+2) =
        (if w i then after (w (i-1)) + 1 else after (w (i-1)) - 1) := by
      rw [code, if_neg (by omega), if_pos rfl, show i+2-3 = i-1 by omega, Nat.add_sub_cancel]
    rw [c1,c2]
    cases w i <;> cases w (i-1) <;> decide
  have c1 : code L w (i+1) = before (w i) := by
    rw [code, if_neg (by omega), if_neg (by omega)]
    split
    · rw [show i = 1 by omega]
    · have ha := h (i-1) (by omega) (by omega)
      rw [show i-1+1 = i by omega] at ha
      rw [show i+1-2 = i-1 by omega]
      cases e : w (i-1) <;> cases f : w i <;> simp [e,f,before,after] at ha ⊢
  have c2 : code L w (i+2) = after (w i) := by
    rw [code, if_neg (by omega), if_neg last, if_neg (by omega), Nat.add_sub_cancel]
  rw [c1,c2]
  cases w i <;> decide

def n := (3/4 : ℝ) • (dir 1 + dir 2)

theorem n_sq : ‖n‖^2 = 3/2 := by
  rw [n, norm_smul, mul_pow, norm_add_sq_real, dir_sq 1 (by decide), dir_sq 2 (by decide),
      dot 1 (by decide) 2 (by decide), Real.norm_eq_abs, sq_abs]
  norm_num

theorem n_perp : ⟪n,t⟫_ℝ = 0 := by
  rw [n, real_inner_smul_left, inner_add_left, ortho 1 (by decide), ortho 2 (by decide)]
  norm_num

private theorem n_project (i : ℕ) (hi : i < 4) :
    ⟪n,dir i⟫_ℝ = if i = 1 ∨ i = 2 then 1 else -1/3 := by
  rw [n, real_inner_smul_left, inner_add_left,
    dot 1 (by decide) i hi, dot 2 (by decide) i hi]
  interval_cases i <;> norm_num

def actual (L : ℕ) (w : ℕ → Bool) (i : ℕ) := dir (code L w i)

theorem actual_unit (L : ℕ) (w : ℕ → Bool) (i : ℕ) : ‖actual L w i‖^2 = 1 :=
  dir_sq _ (code_lt L w i)

theorem actual_orth (L : ℕ) (w : ℕ → Bool) (i : ℕ) : ⟪actual L w i,t⟫_ℝ = 0 :=
  ortho _ (code_lt L w i)

theorem actual_proj (L : ℕ) (w : ℕ → Bool) (i : ℕ) : -1/3 ≤ ⟪n,actual L w i⟫_ℝ := by
  rw [actual, n_project _ (code_lt L w i)]
  split <;> norm_num

theorem actual_center {i : ℕ} (hi : 2 ≤ i) (hj : i < L) :
    ⟪n,actual L w i⟫_ℝ = 1 := by
  rw [actual, n_project _ (code_lt L w i), if_pos (code_center hi hj)]

theorem actual_adj (hL : 5 ≤ L)
    (h : ∀ i, 1 ≤ i → i+4 ≤ L → w i ≠ w (i+1))
    (i : ℕ) (hi : i+2 ≤ L) :
    ⟪actual L w (i+1), actual L w (i+2)⟫_ℝ = 1/3 :=
  dir_next (code_lt _ _ _) (code_lt _ _ _) (code_turn hL h i hi).1

theorem actual_hand (hL : 5 ≤ L)
    (h : ∀ i, 1 ≤ i → i+4 ≤ L → w i ≠ w (i+1))
    (i : ℕ) (hi : i+2 ≤ L) :
    decide (0 < det (-(actual L w (i+1))) (actual L w (i+2))
      ((1/2:ℝ) • (actual L w (i+1) - actual L w (i+2)) - t)) = w i :=
  (orientation _ _ (code_lt _ _ _) (code_lt _ _ _) (code_turn hL h i hi).1).trans
    (code_turn hL h i hi).2

/-- At an end, either repeat the adjacent inner direction or continue
the turn. Choose the latter precisely when the end step bends outward. -/
def virtualStep (p q : V) : V := if ⟪n,p⟫_ℝ = 1 then q else (2/3:ℝ) • p - q

theorem virtualStep_spec {p q : V} (hp : ‖p‖^2 = 1) (hq : ‖q‖^2 = 1)
    (hpq : ⟪p,q⟫_ℝ = 1/3) (hop : ⟪p,t⟫_ℝ = 0) (hoq : ⟪q,t⟫_ℝ = 0)
    (hnp : -1/3 ≤ ⟪n,p⟫_ℝ) (hnq : ⟪n,q⟫_ℝ = 1) :
    ‖virtualStep p q‖^2 = 1 ∧ ⟪p,virtualStep p q⟫_ℝ = 1/3 ∧
    ⟪virtualStep p q,t⟫_ℝ = 0 ∧ ⟪n,virtualStep p q⟫_ℝ ≤ ⟪n,p⟫_ℝ := by
  unfold virtualStep
  split
  next he =>
    exact ⟨hq, hpq, hoq, by rw [hnq,he]⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [norm_sub_sq_real, norm_smul, mul_pow, hp,hq,
        real_inner_smul_left, hpq, Real.norm_eq_abs, sq_abs]
      norm_num
    · rw [inner_sub_right, real_inner_smul_right, hpq, real_inner_self_eq_norm_sq, hp]
      norm_num
    · rw [inner_sub_left, real_inner_smul_left, hop, hoq]
      norm_num
    · rw [inner_sub_right, real_inner_smul_right, hnq]
      linarith only [hnp]

end

end TetraStereo.Combinatorics.HexagonStrip.StrictWalk
