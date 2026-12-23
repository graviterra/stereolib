import TetraStereo.Engine.RingRotorSplitMatrixStampSelect

/-! # A common decoder for position and velocity with vanishing relative errors -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Stamp

variable {ι : Type}

def position (t : ℝ) (y : Record ι) (i : ι) :=
  limsup (fun k => (pick t k y).2 i) atTop

def decoder (t : ℝ) (y : Record ι) : Phase ι :=
  (position t y, fun i => limsup (fun k =>
    ((pick t k y).2 i - position t y i) / ((pick t k y).1 - t)) atTop)

@[fun_prop] theorem position_meas (t : ℝ) : Measurable (position (ι := ι) t) :=
  measurable_pi_lambda _ fun i => Measurable.limsup fun k =>
    (measurable_pi_apply i).comp (pick_meas t k).snd

@[fun_prop] theorem decoder_meas (t : ℝ) : Measurable (decoder (ι := ι) t) :=
  (position_meas t).prodMk (measurable_pi_lambda _ fun i =>
    Measurable.limsup fun k => by fun_prop)

variable {t : ℝ} {y : Record ι}

theorem Near.robust (h : Near t y) (Q : ℝ → ι → ℝ) (v : ι → ℝ)
    (hd : ∀ i, HasDerivAt (fun r => Q r i) (v i) t)
    (herr : ∀ i, Tendsto (fun k => ((pick t k y).2 i - Q (pick t k y).1 i) /
      ((pick t k y).1 - t)) atTop (𝓝 0)) : decoder t y = (Q t,v) := by
  have hv (i : ι) : Tendsto (fun k => ((pick t k y).2 i - Q t i) /
      ((pick t k y).1 - t)) atTop (𝓝 (v i)) := by
    have hg := ((hd i).tendsto_slope_zero_right.comp h.limit).add (herr i)
    simp only [Function.comp_apply,add_sub_cancel,smul_eq_mul,add_zero] at hg
    refine hg.congr fun k => ?_
    simp only [div_eq_mul_inv]
    ring
  have hp (i : ι) : position t y i = Q t i := by
    have hu := ((tendsto_nhdsWithin_iff.mp h.limit).1.mul (hv i)).const_add (Q t i)
    rw [zero_mul,add_zero] at hu
    have ht : Tendsto (fun k => (pick t k y).2 i) atTop (𝓝 (Q t i)) := by
      refine hu.congr fun k => ?_
      rw [mul_div_cancel₀ _ (h.bounds k).1.ne',add_sub_cancel]
    exact ht.limsup_eq
  apply Prod.ext
  · exact funext hp
  funext i
  simp only [decoder,hp]
  exact (hv i).limsup_eq

theorem Near.exact (h : Near t y) (Q : ℝ → ι → ℝ) (v : ι → ℝ)
    (hd : ∀ i, HasDerivAt (fun r => Q r i) (v i) t)
    (he : ∀ n, t < (y n).1 → (y n).2 = Q (y n).1) : decoder t y = (Q t,v) := by
  apply h.robust Q v hd
  intro i
  have hq (k : ℕ) : (pick t k y).2 = Q (pick t k y).1 :=
    he _ (sub_pos.mp (h.bounds k).1)
  simp only [hq,sub_self,zero_div]
  exact tendsto_const_nhds

assert_kernel_only decoder_meas
assert_kernel_only Near.robust
assert_kernel_only Near.exact
end TetraStereo.Engine.RingSaddle.Split.Stamp
