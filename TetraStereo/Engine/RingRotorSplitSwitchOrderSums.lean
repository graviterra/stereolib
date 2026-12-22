import TetraStereo.Engine.RingRotorSplitSwitchOrder

/-! # Scaled sums of two reciprocal excursions -/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace TetraStereo.Engine.RingSaddle.Response.Order
variable {z : ℕ → ℝ} {a : ℝ}

private theorem cancel {f g : ℝ → ℝ} {v : ℝ} (hp : ∀ᶠ n in atTop, 0 < z n)
    (hz : Tendsto z atTop (𝓝 0)) (hg : ContinuousAt g 0) (h0 : g 0 = v)
    (he : ∀ x : ℝ, 0 < x → f x = g x) : Tendsto (fun n => f (z n)) atTop (𝓝 v) := by
  rw [← h0]
  exact (hg.tendsto.comp hz).congr' (hp.mono fun n hn => (he _ hn).symm)

theorem upW (a : ℝ) (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => W a (up a (z n)) / b a (z n)) atTop (𝓝 1) := by
  have hd := D_pos a
  apply cancel (f := fun x => W a (up a x) / b a x) (g := fun x => 1+x^2+4*a*x/D a) hp hz
  · fun_prop (disch := first | positivity | norm_num)
  · norm_num
  intro x hx
  have hi := inv_pos.mpr hx
  rw [up,direct _ _ hi,b]
  field_simp
  ring

theorem upQ (a : ℝ) (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => Q (up a (z n)) * b a (z n)) atTop (𝓝 0) := by
  have hd := D_pos a
  apply cancel (f := fun x => Q (up a x) * b a x) (g := fun x => x^2*(1+x^2)) hp hz
  · fun_prop (disch := first | positivity | norm_num)
  · norm_num
  intro x hx
  have hi := inv_pos.mpr hx
  rw [up,reciprocal _ _ hi,b,e]
  field_simp

theorem downW (a : ℝ) (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => W a (down a (z n)) / b a (z n)) atTop (𝓝 0) := by
  have hd := D_pos a
  apply cancel (f := fun x => W a (down a x) / b a x) (g := fun x => x^2*(1+x^2+4*a*x/D a)) hp hz
  · fun_prop (disch := first | positivity | norm_num)
  · norm_num
  intro x hx
  rw [down,direct _ _ hx,b]
  field_simp

theorem downQ (a : ℝ) (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => Q (down a (z n)) * b a (z n)) atTop (𝓝 1) := by
  have hd := D_pos a
  apply cancel (f := fun x => Q (down a x) * b a x) (g := fun x => x^2+1) hp hz
  · fun_prop (disch := first | positivity | norm_num)
  · norm_num
  intro x hx
  rw [down,reciprocal _ _ hx,b,e]
  field_simp

theorem fallW (a : ℝ) (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => W a (up a (z n) ++ bottom a (z n)) / b a (z n)) atTop (𝓝 1) := by
  have hd := D_pos a
  apply cancel (f := fun x => W a (up a x ++ bottom a x) / b a x) (g := fun x => 1+x^2+4*a*x/D a+x^2*(1+x^4+4*a*x^2/D a)) hp hz
  · fun_prop (disch := first | positivity | norm_num)
  · norm_num
  intro x hx
  have hi := inv_pos.mpr hx
  have hs := sq_pos_of_pos hx
  rw [up,bottom,add_direct _ _ hi,direct _ _ hi,direct _ _ hs,b]
  field_simp
  ring

theorem fallQ (a : ℝ) (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => 1 / (Q (up a (z n) ++ bottom a (z n)) * b a (z n))) atTop (𝓝 0) := by
  have hd := D_pos a
  apply cancel (f := fun x => 1 / (Q (up a x ++ bottom a x) * b a x)) (g := fun x => x^2/(x^4*(1+x^2)+x^4+1)) hp hz
  · fun_prop (disch := first | positivity | norm_num)
  · norm_num
  intro x hx
  have hi := inv_pos.mpr hx
  have hs := sq_pos_of_pos hx
  rw [up,bottom,add_reciprocal _ _ hi,reciprocal _ _ hi,reciprocal _ _ hs,b,e]
  field_simp
  ring

theorem riseW (a : ℝ) (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => b a (z n) / W a (down a (z n) ++ top a (z n))) atTop (𝓝 0) := by
  have hd := D_pos a
  apply cancel (f := fun x => b a x / W a (down a x ++ top a x)) (g := fun x => x^2/(x^4*(1+x^2+4*a*x/D a)+x^4+1+4*a*x^2/D a)) hp hz
  · fun_prop (disch := first | positivity | norm_num)
  · norm_num
  intro x hx
  have hj := inv_pos.mpr (sq_pos_of_pos hx)
  rw [down,top,add_direct _ _ hx,direct _ _ hx,direct _ _ hj,b]
  field_simp
  ring

theorem riseQ (a : ℝ) (hp : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => Q (down a (z n) ++ top a (z n)) * b a (z n)) atTop (𝓝 1) := by
  have hd := D_pos a
  apply cancel (f := fun x => Q (down a x ++ top a x) * b a x) (g := fun x => 1+x^2+x^2*(1+x^4)) hp hz
  · fun_prop (disch := first | positivity | norm_num)
  · norm_num
  intro x hx
  have hj := inv_pos.mpr (sq_pos_of_pos hx)
  rw [down,top,add_reciprocal _ _ hx,reciprocal _ _ hx,reciprocal _ _ hj,b,e]
  field_simp
  ring

assert_kernel_only riseW
assert_kernel_only fallQ
end TetraStereo.Engine.RingSaddle.Response.Order
