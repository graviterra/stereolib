import TetraStereo.Engine.RingRotorSplitSwitchOrderTail

/-!
# An eight-step family with opposite switch profiles

Each comparison has the same positive displacement variance at every step
and exactly the same multiset of ratios. The ratios vary with z and are
not bounded away from zero or infinity as z tends to zero.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace TetraStereo.Engine.RingSaddle.Response.Order

variable {a t : ℝ} {z : ℕ → ℝ}

theorem rising_profile (ha : 0 ≤ a) (ht : 0 < t)
    (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => reading a (rising a (z n)) t / b a (z n)) atTop (𝓝 (1+t)) := by
  have hl := (tendsto_const_nhds (x := (1:ℝ))).div
    ((riseW a hp hz).add ((riseQ a hp hz).div_const t)) (by positivity)
  have hh := (downW a hp hz).add
    ((tendsto_const_nhds (x := t)).div (downQ a hp hz) one_ne_zero)
  rw [zero_add,one_div,one_div,inv_inv] at hl
  rw [zero_add,div_one] at hh
  apply rise (u := fun i => up a (z i))
    (v := fun i => down a (z i) ++ (top a (z i) ++ bottom a (z i)))
    ha ht _ (upW a hp hz) (upQ a hp hz)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
    · filter_upwards [hp] with i hi
      rw [up,returns a _ (inv_pos.mpr hi),one_mul]
      exact (down_tail ha hi ht).1
    · filter_upwards [hp] with i hi
      rw [up,returns a _ (inv_pos.mpr hi),one_mul]
      exact (down_tail ha hi ht).2
  · filter_upwards [hp] with i hi
    have hs := sq_pos_of_pos hi
    exact ⟨admissible _ _ (inv_pos.mpr hi),concatenated (admissible _ _ hi)
      (concatenated (admissible _ _ (inv_pos.mpr hs)) (admissible _ _ hs)), b_pos _ hi⟩

theorem falling_profile (ha : 0 ≤ a) (ht : 0 < t)
    (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => reading a (falling a (z n)) t / b a (z n)) atTop (𝓝 (t/(1+t))) := by
  have hl := shunt_lim ((upQ a hp hz).div_const t) (upW a hp hz) (by simp) zero_le_one
  have hh := (fallW a hp hz).add ((fallQ a hp hz).const_mul t)
  rw [show shunt (0/t) 1 = 1 by simp [shunt]] at hl
  rw [mul_zero,add_zero] at hh
  apply fall (u := fun i => down a (z i))
    (v := fun i => up a (z i) ++ (bottom a (z i) ++ top a (z i)))
    ha ht _ (downW a hp hz) (downQ a hp hz)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
    · filter_upwards [hp] with i hi
      rw [down,returns a _ hi,one_mul]
      exact (up_tail ha hi ht).1
    · filter_upwards [hp] with i hi
      rw [down,returns a _ hi,one_mul]
      exact (up_tail ha hi ht).2
  · filter_upwards [hp] with i hi
    have hs := sq_pos_of_pos hi
    exact ⟨admissible _ _ hi,concatenated (admissible _ _ (inv_pos.mpr hi))
      (concatenated (admissible _ _ hs) (admissible _ _ (inv_pos.mpr hs))),b_pos _ hi⟩

theorem halving (ha : 0 ≤ a)
    (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => reading a (rising a (z n)) 4 / reading a (rising a (z n)) 1)
      atTop (𝓝 (5/2)) ∧
    Tendsto (fun n => reading a (falling a (z n)) 4 / reading a (falling a (z n)) 1)
      atTop (𝓝 (8/5)) := by
  have hr := (rising_profile ha (t := 4) (by norm_num) hp hz).div
    (rising_profile ha zero_lt_one hp hz) (by norm_num)
  have hf := (falling_profile ha (t := 4) (by norm_num) hp hz).div
    (falling_profile ha zero_lt_one hp hz) (by norm_num)
  rw [show ((1+4)/(1+1):ℝ) = 5/2 by norm_num] at hr
  rw [show ((4/(1+4))/(1/(1+1)):ℝ) = 8/5 by norm_num] at hf
  exact ⟨hr.congr' (hp.mono fun _ hx => div_div_div_cancel_right₀ (b_pos a hx).ne' _ _),
    hf.congr' (hp.mono fun _ hx => div_div_div_cancel_right₀ (b_pos a hx).ne' _ _)⟩

assert_kernel_only rising_profile
assert_kernel_only falling_profile
assert_kernel_only halving
end TetraStereo.Engine.RingSaddle.Response.Order
