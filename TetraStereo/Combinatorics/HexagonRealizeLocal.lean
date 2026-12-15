import TetraStereo.Combinatorics.HexagonRealizeBasis

/-! # From a bounded code to local tetrahedral geometry

The zeroth and final directions are virtual. They supply the two end
rungs, so the same formula for the middle site holds at every index.
-/

namespace TetraStereo.Combinatorics.HexagonStrip.Four

noncomputable section

open scoped InnerProductSpace

def y (w : ℕ → ℕ) : ℕ → V
  | 0 => 0
  | n+1 => y w n + dir (w (n+1))

theorem shift (w : ℕ → ℕ) (i : ℕ) :
    y w (i+1) = y w i + dir (w (i+1)) := by
  rw [y]

def outer (w : ℕ → ℕ) (v : V) (i : ℕ) := y w i + v

def mid (w : ℕ → ℕ) (i : ℕ) :=
  y w i + (1/2:ℝ) • (dir (w i) - dir (w (i+1)))

theorem along (w : ℕ → ℕ) (v : V) (i : ℕ) :
    outer w v (i+1) - outer w v i = dir (w (i+1)) := by
  unfold outer
  rw [shift]
  module

theorem dir_sq (i : ℕ) (hi : i < 4) : ‖dir i‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, dot i hi i hi, if_pos rfl]

theorem dir_next {i j : ℕ} (hi : i < 4) (hj : j < 4)
    (hadj : i+1=j ∨ j+1=i) : ⟪dir i, dir j⟫_ℝ = 1/3 := by
  rw [dot i hi j hj, if_neg (show i ≠ j by omega), if_pos hadj]

private theorem metr (p q v : V)
    (hp : ‖p‖ ^ 2 = 1) (hq : ‖q‖ ^ 2 = 1) (hv : ‖v‖ ^ 2 = 2/3)
    (hpq : ⟪p,q⟫_ℝ = 1/3) (hpv : ⟪p,v⟫_ℝ = 0) (hqv : ⟪q,v⟫_ℝ = 0) :
    ‖v - (1/2:ℝ) • (p - q)‖ ^ 2 = 1 ∧
    ‖v - p - (1/2:ℝ) • (p - q)‖ ^ 2 = 8/3 ∧
    ‖v + q - (1/2:ℝ) • (p - q)‖ ^ 2 = 8/3 ∧
    ‖p + q‖ ^ 2 = 8/3 := by
  have hqp : ⟪q,p⟫_ℝ = 1/3 := (real_inner_comm p q).trans hpq
  have hvp : ⟪v,p⟫_ℝ = 0 := (real_inner_comm p v).trans hpv
  have hvq : ⟪v,q⟫_ℝ = 0 := (real_inner_comm q v).trans hqv
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [← real_inner_self_eq_norm_sq] <;>
    simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right] <;>
    simp only [real_inner_self_eq_norm_sq,
      hp, hq, hv, hpq, hqp, hpv, hvp, hqv, hvq] <;> norm_num

variable {L : ℕ} {w : ℕ → ℕ}

theorem rail (hw : ∀ i, i ≤ L+1 → w i < 4)
    (hadj : ∀ i, i ≤ L → w i + 1 = w (i+1) ∨ w (i+1) + 1 = w i)
    (v : V) (hv : ‖v‖ ^ 2 = 2/3) (ho : ∀ i < 4, ⟪dir i,v⟫_ℝ = 0) :
    Rail L (outer w v) (mid w) := by
  have hm := fun i (hi : i ≤ L) =>
    metr (dir (w i)) (dir (w (i+1))) v
      (dir_sq _ (hw i (by omega))) (dir_sq _ (hw (i+1) (by omega))) hv
      (dir_next (hw i (by omega)) (hw (i+1) (by omega)) (hadj i hi))
      (ho _ (hw i (by omega))) (ho _ (hw (i+1) (by omega)))
  constructor
  · intro i hi
    rw [show outer w v i - mid w i =
        v - (1/2:ℝ) • (dir (w i) - dir (w (i+1))) by unfold outer mid; module]
    exact (hm i hi).1
  · intro i hi
    rw [along]
    exact dir_sq _ (hw _ (by omega))
  · intro i hi
    rw [show outer w v i - mid w (i+1) =
        v - dir (w (i+1)) - (1/2:ℝ) • (dir (w (i+1)) - dir (w (i+2))) by
          unfold outer mid; rw [shift]; module]
    exact (hm (i+1) (by omega)).2.1
  · intro i hi
    rw [show outer w v (i+1) - mid w i =
        v + dir (w (i+1)) - (1/2:ℝ) • (dir (w i) - dir (w (i+1))) by
          unfold outer mid; rw [shift]; module]
    exact (hm i hi.le).2.2.1
  · intro i hi
    rw [show outer w v (i+2) - outer w v i = dir (w (i+1)) + dir (w (i+2)) by
          unfold outer; rw [shift w (i+1), shift]; module]
    exact (hm (i+1) (by omega)).2.2.2

theorem ideal (hw : ∀ i, i ≤ L+1 → w i < 4)
    (hadj : ∀ i, i ≤ L → w i + 1 = w (i+1) ∨ w (i+1) + 1 = w i) :
    Ideal L (outer w t) (mid w) (outer w (-t)) := by
  refine ⟨rail hw hadj t t_sq ortho, rail hw hadj (-t) ?_ ?_, ?_⟩
  · rw [norm_neg, t_sq]
  · intro i hi
    rw [inner_neg_right, ortho i hi, neg_zero]
  · intro i _
    rw [show outer w t i - outer w (-t) i = t + t by unfold outer; module]
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq, t_sq]
    norm_num

theorem indexed_hand (hw : ∀ i, i ≤ L+1 → w i < 4)
    (hadj : ∀ i, i ≤ L → w i + 1 = w (i+1) ∨ w (i+1) + 1 = w i)
    (i : ℕ) (hi : i+2 ≤ L) :
    hand (outer w t) (mid w) i = decide (w (i+1) < w (i+2)) := by
  unfold hand
  rw [← neg_sub (outer w t (i+1)) (outer w t i), along, along w t (i+1),
    show mid w (i+1) - outer w t (i+1) =
      (1/2:ℝ) • (dir (w (i+1)) - dir (w (i+2))) - t by unfold outer mid; module]
  exact orientation _ _ (hw _ (by omega)) (hw _ (by omega)) (hadj _ (by omega))

assert_kernel_only ideal
assert_kernel_only indexed_hand

end

end TetraStereo.Combinatorics.HexagonStrip.Four
