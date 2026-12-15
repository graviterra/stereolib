import TetraStereo.Combinatorics.HexagonCollision

/-!
# Stability under errors in the two-step transfer

The same quadratic form is invariant under both branch choices. Taking
the square root gives an error growing at most linearly in step number
and at most quadratically after summing displacements.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

open scoped InnerProductSpace

/-- Squared length of the two-step error in the preserved metric. -/
def pairError (a b : V) : ℝ :=
  8 / 9 * ‖a‖ ^ 2 + ‖b - (1/3 : ℝ) • a‖ ^ 2

theorem pairError_swap (a b : V) : pairError b a = pairError a b := by
  unfold pairError
  simp only [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3),
    real_inner_smul_right, real_inner_comm a b]
  ring

theorem pairError_turn (a b : V) :
    pairError b ((2/3 : ℝ) • b - a) = pairError a b := by
  rw [← pairError_swap a b]
  unfold pairError
  rw [show (2/3 : ℝ) • b - a - (1/3 : ℝ) • b = -(a - (1/3 : ℝ) • b) by module,
    norm_neg]

/-- A perturbation of only the second component costs at most its norm. -/
theorem pairError_add {a b c : V} {B D : ℝ} (hB : 0 ≤ B)
    (hp : pairError a b ≤ B^2) (hc : ‖c‖ ≤ D) :
    pairError a (b+c) ≤ (B+D)^2 := by
  unfold pairError at *
  rw [show b + c - (1/3 : ℝ) • a = (b - (1/3 : ℝ) • a) + c by module]
  have hn : ‖b - (1/3 : ℝ) • a‖ ≤ B := by
    nlinarith only [hp, hB, sq_nonneg ‖a‖]
  have ht := (norm_add_le (b - (1/3 : ℝ) • a) c).trans
    (add_le_add (le_refl _) hc)
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hc' := (norm_nonneg _).trans hc
  linarith only [hp, hs, mul_le_mul_of_nonneg_right hn hc']

theorem drift {L : ℕ} {δ : ℝ} (hd : 0 ≤ δ) {u v : ℕ → V} {s : ℕ → Bool}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (hv : ∀ i, i+2 < L → v (i+2) =
      if s i = s (i+1) then (2/3:ℝ) • v (i+1) - v i else v i)
    (hu : ∀ i, i+2 < L →
      ‖u (i+2) - (if s i = s (i+1) then (2/3:ℝ) • u (i+1) - u i else u i)‖ ≤ 15*δ)
    (i : ℕ) (hi : i < L) : ‖u i - v i‖ ≤ 17 * i * δ := by
  have aux (n : ℕ) (hn : n+1 < L) :
      pairError (u n - v n) (u (n+1) - v (n+1)) ≤ (15 * n * δ)^2 := by
    induction n with
    | zero => simp [h0, h1, pairError]
    | succ n ih =>
      have prev := ih (by omega)
      have err := hu n hn
      rw [hv n hn, Nat.cast_succ, show 15 * ((n:ℝ)+1) * δ =
        15 * n * δ + 15 * δ by ring]
      have nn : 0 ≤ 15 * (n:ℝ) * δ :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hd
      by_cases h : s n = s (n+1)
      · rw [if_pos h] at err ⊢
        rw [← pairError_turn] at prev
        have e := pairError_add nn prev err
        convert e using 2
        module
      · rw [if_neg h] at err ⊢
        rw [← pairError_swap] at prev
        have e := pairError_add nn prev err
        convert e using 2
        module
  cases i with
  | zero => simp [h0]
  | succ n =>
    have h := aux n hi
    rw [pairError_swap] at h
    unfold pairError at h
    have nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hnn : 0 ≤ 17 * (n:ℝ) * δ :=
      mul_nonneg (mul_nonneg (by norm_num) nn) hd
    have he : ‖u (n+1) - v (n+1)‖ ≤ 17 * n * δ := by
      nlinarith only [h, hnn, sq_nonneg ‖u n - v n - (1/3:ℝ) • (u (n+1)-v (n+1))‖,
        sq_nonneg ((n:ℝ)*δ)]
    rw [Nat.cast_succ]
    linarith only [hd, he]

theorem displacement {L : ℕ} {δ : ℝ} (hd : 0 ≤ δ) {A C : ℕ → V}
    (hstep : ∀ i, i < L → ‖step A i - step C i‖ ≤ 17 * i * δ)
    (i j : ℕ) (hij : i < j) (hj : j ≤ L) :
    ‖(A j - A i) - (C j - C i)‖ ≤ 9 * (L:ℝ)^2 * δ := by
  have aux (k : ℕ) (hik : i ≤ k) (hk : k ≤ L) :
      ‖(A k - A i) - (C k - C i)‖ ≤ 9 * (k:ℝ)^2 * δ := by
    induction k, hik using Nat.le_induction with
    | base =>
      simpa using (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (sq_nonneg (i:ℝ))) hd)
    | succ k _ ih =>
      rw [show (A (k+1) - A i) - (C (k+1) - C i) =
        ((A k - A i) - (C k - C i)) + (step A k - step C k) by unfold step; module,
        Nat.cast_succ]
      refine (norm_add_le _ _).trans ((add_le_add (ih (by omega)) (hstep k hk)).trans ?_)
      linarith only [hd, mul_nonneg (Nat.cast_nonneg k) hd]
  exact (aux j hij.le hj).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hj) 2) (by norm_num)) hd)

assert_kernel_only pairError_swap
assert_kernel_only pairError_turn
assert_kernel_only pairError_add
assert_kernel_only drift
assert_kernel_only displacement

end

end TetraStereo.Combinatorics.HexagonStrip
