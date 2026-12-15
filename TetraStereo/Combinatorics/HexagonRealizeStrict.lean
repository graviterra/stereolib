import TetraStereo.Combinatorics.HexagonRealizeStrictWalk

/-!
# Constructing a strip for any prescribed alternating interior

Two independent choices of the end turns need special care. We use
virtual end directions that also preserve the bisector estimates needed
to separate the nonbonded sites.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

open scoped InnerProductSpace

namespace StrictWalk

open Four

variable {L : ℕ} {w : ℕ → Bool}

def walk (L : ℕ) (w : ℕ → Bool) (i : ℕ) : V :=
  if i = 0 then virtualStep (actual L w 1) (actual L w 2)
  else if i = L+1 then virtualStep (actual L w L) (actual L w (L-1))
  else actual L w i

def path (u : ℕ → V) : ℕ → V
  | 0 => 0
  | i+1 => path u i + u (i+1)

private theorem walk_real (w : ℕ → Bool) {i : ℕ} (hi : 1 ≤ i) (hj : i ≤ L) :
    walk L w i = actual L w i := by
  rw [walk, if_neg (by omega), if_neg (by omega)]

theorem plan (hL : 5 ≤ L) (h : ∀ i, 1 ≤ i → i+4 ≤ L → w i ≠ w (i+1)) :
    StrictPlan L (path (walk L w)) (walk L w) t n := by
  have first : walk L w 0 = virtualStep (actual L w 1) (actual L w 2) := by simp [walk]
  have last : walk L w (L+1) =
      virtualStep (actual L w L) (actual L w (L-1)) := by simp [walk]
  have left := virtualStep_spec (actual_unit L w 1) (actual_unit L w 2)
    (actual_adj hL h 0 (by omega)) (actual_orth _ _ _) (actual_orth _ _ _)
    (actual_proj _ _ _) (actual_center le_rfl (by omega))
  have dr : ⟪actual L w L, actual L w (L-1)⟫_ℝ = 1/3 := by
    have hx := actual_adj hL h (L-2) (by omega)
    rw [show L-2+1 = L-1 by omega, show L-2+2 = L by omega, real_inner_comm] at hx
    exact hx
  have right := virtualStep_spec (actual_unit L w L) (actual_unit L w (L-1)) dr
    (actual_orth _ _ _) (actual_orth _ _ _) (actual_proj _ _ _)
    (actual_center (by omega) (by omega))
  refine ⟨?_,?_,?_,?_,t_sq,n_sq,n_perp,?_,?_,?_,?_,?_⟩
  · intro i _
    rw [path]
  · intro i hi
    rcases (show i = 0 ∨ i = L+1 ∨ (1 ≤ i ∧ i ≤ L) by omega) with rfl|rfl|⟨hs,he⟩
    · rw [first]; exact left.1
    · rw [last]; exact right.1
    · rw [walk_real _ hs he]; exact actual_unit _ _ _
  · intro i hi
    rcases (show i = 0 ∨ i = L ∨ (1 ≤ i ∧ i < L) by omega) with h0|hl|⟨hs,he⟩
    · rw [h0, first, walk_real w (by omega) (by omega), real_inner_comm]
      exact left.2.1
    · rw [hl, last, walk_real w (by omega) (by omega)]
      exact right.2.1
    · rw [walk_real w hs he.le, walk_real w (by omega) he]
      have hd := actual_adj hL h (i-1) (by omega)
      rwa [show i-1+1=i by omega, show i-1+2=i+1 by omega] at hd
  · intro i hi
    rcases (show i = 0 ∨ i = L+1 ∨ (1 ≤ i ∧ i ≤ L) by omega) with rfl|rfl|⟨hs,he⟩
    · rw [first]; exact left.2.2.1
    · rw [last]; exact right.2.2.1
    · rw [walk_real _ hs he]; exact actual_orth _ _ _
  · intro i hi hj
    rw [walk_real _ (by omega) hj.le, actual_center hi hj]
  · rw [walk_real w le_rfl (by omega)]; exact actual_proj _ _ _
  · rw [walk_real w (by omega) le_rfl]; exact actual_proj _ _ _
  · rw [first, walk_real w le_rfl (by omega)]; exact left.2.2.2
  · rw [last, walk_real w (by omega) le_rfl]; exact right.2.2.2

theorem walk_hand (hL : 5 ≤ L) (h : ∀ i, 1 ≤ i → i+4 ≤ L → w i ≠ w (i+1))
    (i : ℕ) (hi : i+2 ≤ L) :
    let u := walk L w
    let y := path u
    hand (fun j => y j + t) (fun j => y j + (1/2:ℝ) • (u j - u (j+1))) i = w i := by
  let u := walk L w
  let y := path u
  have p : y i + t - (y (i+1) + t) = -u (i+1) := by
    unfold y; rw [path]; module
  have q : y (i+2) + t - (y (i+1) + t) = u (i+2) := by
    unfold y; rw [path]; module
  have g : y (i+1) + (1/2:ℝ) • (u (i+1) - u (i+2)) - (y (i+1) + t) =
      (1/2:ℝ) • (u (i+1) - u (i+2)) - t := by module
  change hand (fun j => y j + t) (fun j => y j + (1/2:ℝ) • (u j - u (j+1))) i = w i
  unfold hand
  rw [p,q,g]
  unfold u
  rw [walk_real w (i:=i+1) (by omega) (by omega), walk_real w (i:=i+2) (by omega) hi]
  exact actual_hand hL h i hi

end StrictWalk

namespace StrictPlan

variable {L : ℕ} {y u : ℕ → V} {t n : V}

private theorem rail (h : StrictPlan L y u t n)
    (z : V) (hz : ‖z‖^2 = 2/3) (hzp : ∀ i, i ≤ L+1 → ⟪u i,z⟫_ℝ = 0) :
    Rail L (fun i => y i + z) (fun i => y i + (1/2:ℝ) • (u i - u (i+1))) := by
  have pairs (i : ℕ) (hi : i ≤ L) :
      ‖z - (1/2:ℝ) • (u i-u (i+1))‖^2 = 1 ∧
      ‖z - u i - (1/2:ℝ) • (u i-u (i+1))‖^2 = 8/3 ∧
      ‖z + u (i+1) - (1/2:ℝ) • (u i-u (i+1))‖^2 = 8/3 := by
    have h₁ := h.unit i (by omega)
    have h₂ := h.unit (i+1) (by omega)
    have o₁ := hzp i (by omega)
    have o₂ := hzp (i+1) (by omega)
    refine ⟨?_,?_,?_⟩ <;>
      rw [← real_inner_self_eq_norm_sq] <;>
      simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right] <;>
      simp only [real_inner_self_eq_norm_sq, h₁, h₂, hz, real_inner_comm (u i) (u (i+1)),
        real_inner_comm (u i) z, real_inner_comm (u (i+1)) z, h.adj i hi, o₁, o₂] <;> norm_num
  constructor
  · intro i hi
    rw [add_sub_add_left_eq_sub]
    exact (pairs i hi).1
  · intro i hi
    rw [add_sub_add_right_eq_sub, h.step i hi, add_sub_cancel_left]
    exact h.unit _ (by omega)
  · intro i hi
    rw [h.step i hi, show y i + z - (y i + u (i+1) +
      (1/2:ℝ) • (u (i+1) - u (i+2))) =
      z - u (i+1) - (1/2:ℝ) • (u (i+1) - u (i+2)) by module]
    exact (pairs (i+1) hi).2.1
  · intro i hi
    rw [h.step i hi, show y i + u (i+1) + z - (y i +
      (1/2:ℝ) • (u i - u (i+1))) =
      z + u (i+1) - (1/2:ℝ) • (u i - u (i+1)) by module]
    exact (pairs i hi.le).2.2
  · intro i hi
    rw [add_sub_add_right_eq_sub, h.step (i+1) hi, h.step i (by omega),
      show y i + u (i+1) + u (i+2) - y i = u (i+1) + u (i+2) by module,
      norm_add_sq_real, h.adj (i+1) (by omega), h.unit (i+1) (by omega), h.unit (i+2) (by omega)]
    norm_num

theorem ideal (h : StrictPlan L y u t n) :
    Ideal L (fun i => y i + t) (fun i => y i + (1/2:ℝ) • (u i - u (i+1)))
      (fun i => y i - t) := by
  refine ⟨h.rail t h.height h.orth, ?_, ?_⟩
  · have o (i : ℕ) (hi : i ≤ L+1) : ⟪u i,-t⟫_ℝ = 0 := by
      rw [inner_neg_right, h.orth i hi, neg_zero]
    simpa only [sub_eq_add_neg] using h.rail (-t) (by rw [norm_neg,h.height]) o
  · intro i _
    rw [show y i + t - (y i - t) = t + t by module, norm_add_sq_real,
      real_inner_self_eq_norm_sq, h.height]
    norm_num

end StrictPlan

theorem strict_plan {L : ℕ} {w : ℕ → Bool} (hL : 5 ≤ L)
    (h : ∀ i, 1 ≤ i → i+4 ≤ L → w i ≠ w (i+1)) :
    ∃ y u t n, StrictPlan L y u t n ∧
      Ideal L (fun i => y i + t) (fun i => y i + (1/2:ℝ) • (u i - u (i+1)))
        (fun i => y i - t) ∧
      ∀ i, i+2 ≤ L →
        hand (fun j => y j + t) (fun j => y j + (1/2:ℝ) • (u j - u (j+1))) i = w i := by
  have hp := StrictWalk.plan hL h
  exact ⟨_, _, _, _, hp, hp.ideal, StrictWalk.walk_hand hL h⟩

assert_kernel_only StrictPlan.ideal
assert_kernel_only strict_plan

end

end TetraStereo.Combinatorics.HexagonStrip
