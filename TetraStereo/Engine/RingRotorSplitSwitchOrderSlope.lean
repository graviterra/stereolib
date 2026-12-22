import TetraStereo.Engine.RingRotorSplitSwitchOrderLimit
import TetraStereo.Engine.RingRotorSplitConcaveGain
import TetraStereo.Engine.RingRotorSplitForced
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Physical scores and their marginal responses in the two orderings -/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace TetraStereo.Engine.RingSaddle.Response.Order
open Bridge.Scale
variable {a t : ℝ} {z : ℕ → ℝ}

theorem log_slope {J : ℕ → ℝ → ℝ} {A : ℝ → ℝ} {v : ℝ} {s : ℕ → ℝ}
    (ht : 0 < t) (hs : ∀ᶠ n in atTop, 0 < s n ∧ Shape (J n))
    (hl : ∀ x > 0, Tendsto (fun n => J n x / s n) atTop (𝓝 (A x)))
    (ha : 0 < A t) (hd : HasDerivAt A v t) :
    Tendsto (fun n => response (J n) t) atTop (𝓝 (t*v / A t)) := by
  apply slope_profile (t := fun _ => t) (A := fun k => A (k*t) / A t)
  · filter_upwards [hs,(hl t ht).eventually (lt_mem_nhds ha)] with n hn h
    exact ⟨hn.2,ht,by simpa using (lt_div_iff₀ hn.1).mp h⟩
  · intro k hk
    have hk' := zero_lt_one.trans hk
    exact ((hl (k*t) (by positivity)).div (hl t ht) ha.ne').congr'
      (hs.mono fun _ hn => div_div_div_cancel_right₀ hn.1.ne' _ _)
  · rw [one_mul,div_self ha.ne']
  · have hh : HasDerivAt A v (1*t) := by simpa using hd
    convert (hh.comp 1 ((hasDerivAt_id' (1:ℝ)).mul_const t)).div_const (A t) using 1
    simp [mul_comm]

set_option maxHeartbeats 700000 in
theorem both_slopes (ha : 0 ≤ a) (ht : 0 < t) (hp : ∀ᶠ n in atTop, 0 < z n)
    (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => response (reading a (rising a (z n))) t) atTop (𝓝 (t/(1+t))) ∧
    Tendsto (fun n => response (reading a (falling a (z n))) t) atTop (𝓝 (1/(1+t))) := by
  constructor
  · have hd : HasDerivAt (fun x : ℝ => 1+x) 1 t := (hasDerivAt_id' t).const_add 1
    refine (show t * 1 / (1+t) = t/(1+t) by ring) ▸
      log_slope (A := fun x => 1+x) (s := fun i => b a (z i)) (J := fun i => reading a (rising a (z i))) ht ?_ (fun _ hx => rising_profile ha hx hp hz) (by positivity) hd
    filter_upwards [hp] with n hn
    have hs := sq_pos_of_pos hn
    exact ⟨b_pos _ hn,finite_shape _ (concatenated (admissible _ _ (inv_pos.mpr hn))
      (concatenated (admissible _ _ hn) (concatenated (admissible _ _ (inv_pos.mpr hs))
        (admissible _ _ hs)))).valid⟩
  · have hd : HasDerivAt (fun x : ℝ => x/(1+x)) (1/(1+t)^2) t := by
      convert (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) (by dsimp; positivity)
        using 1
      ring
    rw [show 1/(1+t) = t * (1/(1+t)^2) / (t/(1+t)) by field_simp]
    refine log_slope (A := fun x => x/(1+x)) (s := fun i => b a (z i)) (J := fun i => reading a (falling a (z i))) ht ?_ (fun _ hx => falling_profile ha hx hp hz) (by positivity) hd
    filter_upwards [hp] with n hn
    have hs := sq_pos_of_pos hn
    exact ⟨b_pos _ hn,finite_shape _ (concatenated (admissible _ _ hn)
      (concatenated (admissible _ _ (inv_pos.mpr hn)) (concatenated (admissible _ _ hs)
        (admissible _ _ (inv_pos.mpr hs))))).valid⟩


theorem measured (M : Launch.Scheme) (q d : ℝ) (ht : 0 < t) {w : Word} (hw : Good w) :
    M.information (scale t w) q d = reading M.a w t :=
  M.information_eq (hw.scale_good ht).valid q d

theorem physical_halving (M : Launch.Scheme) (q d : ℝ) (ha : 0 ≤ M.a)
    (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    let ratio := fun w => M.information (scale 4 w) q d / M.information (scale 1 w) q d
    Tendsto (fun n => ratio (rising M.a (z n))) atTop (𝓝 (5/2)) ∧
    Tendsto (fun n => ratio (falling M.a (z n))) atTop (𝓝 (8/5)) := by
  have he (w : Word) (hw : Good w) :
      reading M.a w 4 / reading M.a w 1 =
      M.information (scale 4 w) q d / M.information (scale 1 w) q d := by
    rw [measured M q d (by norm_num) hw,measured M q d zero_lt_one hw]
  obtain ⟨hr,hf⟩ := halving ha hp hz
  refine ⟨hr.congr' ?_,hf.congr' ?_⟩
  · filter_upwards [hp] with n hn
    have hs := sq_pos_of_pos hn
    exact he _ (concatenated (admissible _ _ (inv_pos.mpr hn))
      (concatenated (admissible _ _ hn) (concatenated (admissible _ _ (inv_pos.mpr hs))
        (admissible _ _ hs))))
  · filter_upwards [hp] with n hn
    have hs := sq_pos_of_pos hn
    exact he _ (concatenated (admissible _ _ hn)
      (concatenated (admissible _ _ (inv_pos.mpr hn)) (concatenated (admissible _ _ hs)
        (admissible _ _ (inv_pos.mpr hs)))))

assert_kernel_only both_slopes
assert_kernel_only physical_halving
end TetraStereo.Engine.RingSaddle.Response.Order
