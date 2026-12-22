import TetraStereo.Engine.RingRotorSplitResponseLimit

/-! # Exponential rates for the two sampled prefix sums -/
set_option autoImplicit false
noncomputable section
open Real Filter Set Topology
namespace TetraStereo.Engine.RingSaddle.Response.Clock
open Extrema
variable {f : ℝ → ℝ} {S : ℕ → ℕ → ℝ} {L X Y : ℕ → ℝ} {x y v c a : ℝ}

structure Growth (L X : ℕ → ℝ) (x : ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < X n
  lim : Tendsto (fun n => log (X n) / (2 * L n)) atTop (𝓝 x)

theorem Growth.mul (hx : Growth L X x) (hy : Growth L Y y) :
    Growth L (fun n => X n * Y n) (x+y) := by
  constructor
  · exact (hx.pos.and hy.pos).mono fun _ h => mul_pos h.1 h.2
  · apply (hx.lim.add hy.lim).congr'
    filter_upwards [hx.pos,hy.pos] with n hn hm
    rw [log_mul hn.ne' hm.ne',add_div]

theorem Growth.div (hx : Growth L X x) (hy : Growth L Y y) :
    Growth L (fun n => X n / Y n) (x-y) := by
  constructor
  · exact (hx.pos.and hy.pos).mono fun _ h => div_pos h.1 h.2
  · apply (hx.lim.sub hy.lim).congr'
    filter_upwards [hx.pos,hy.pos] with n hn hm
    rw [log_div hn.ne' hm.ne',sub_div]

theorem Growth.vanish (hx : Growth L X x) (hl : Tendsto L atTop atTop) (hn : x < 0) :
    Tendsto X atTop (𝓝 0) := by
  have hg := tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (hx.pos.mono fun _ h => h.le) ?_
  filter_upwards [hx.lim.eventually (gt_mem_nhds (show x < x/2 by linarith)),
    hl.eventually (eventually_gt_atTop 0),hx.pos] with n he hp hz
  rw [Function.comp_apply,← log_le_iff_le_exp hz]
  rw [div_lt_iff₀ (by positivity : 0 < 2 * L n)] at he
  linarith

def base (L : ℕ → ℝ) (c : ℝ) (n : ℕ) := exp (2*(c*L n))
def idx (f : ℝ → ℝ) (L : ℕ → ℝ) (v c : ℝ) (n : ℕ) :=
  lengthAt (L n) v (hit f c)

theorem Tracks.base (h : Tracks f S L v) (c : ℝ) : Growth L (Clock.base L c) c := by
  refine ⟨Eventually.of_forall (fun _ => exp_pos _),?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  have hp := h.scale n
  rw [Clock.base,log_exp]
  field_simp

theorem Tracks.charge (h : Tracks f S L v) (hf : Extrema.Path f) (ha : 0 ≤ a) (c : ℝ) :
    Growth L (fun n => Clock.charge a (idx f L v c n)) 0 := by
  let T := hit f c
  let C := log (2*(T/v+1)*(1+a)^2)
  have hz : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have he := ((tendsto_const_nhds (x := C)).div_atTop h.large).add
    ((hz.comp h.large).const_mul 2)
  rw [mul_zero,add_zero] at he
  have hone := (h.span hf one_pos c).mono fun n hn => hn.one ha
  refine ⟨hone.mono (fun _ hn => zero_lt_one.trans_le hn),?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [hone] with n hn
    exact div_nonneg (log_nonneg hn) (by have := h.scale n; positivity)
  · filter_upwards [hone,h.large.eventually (eventually_ge_atTop 1)] with n hn hl
    have hp := h.scale n
    have hc : log (Clock.charge a (idx f L v c n)) ≤ C + 2*log (L n) :=
      (log_le_log (zero_lt_one.trans_le hn) (by dsimp [T]; linarith)).trans
        (cost ha h.pos (hf.hit_nonneg c) hl)
    change _ ≤ C / L n + 2 * (log (L n) / L n)
    field_simp
    change 1 ≤ Clock.charge a (idx f L v c n) at hn
    linarith [log_nonneg hn]

theorem Tracks.estimate (h : Tracks f S L v) (hf : Extrema.Path f) (ha : 0 ≤ a)
    (he : ∀ ε > 0, ∀ᶠ n in atTop,
      exp (2 * (x * L n - ε * L n)) ≤ X n ∧
      X n ≤ Clock.charge a (idx f L v c n) * exp (2 * (x * L n + ε * L n))) :
    Growth L X x := by
  refine ⟨(he 1 one_pos).mono (fun _ hn => (exp_pos _).trans_le hn.1),?_⟩
  have hg := h.charge hf ha c
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he _ (half_pos hε), hg.pos,
    hg.lim.eventually (gt_mem_nhds (half_pos hε))] with n hn hp hb
  have hl := h.scale n
  have hu := log_le_log ((exp_pos _).trans_le hn.1) hn.2
  have hd := log_le_log (exp_pos _) hn.1
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at hu
  rw [log_exp] at hd
  rw [Real.dist_eq,abs_lt]
  field_simp at hb
  constructor <;> field_simp <;> nlinarith only [hb,hu,hd,mul_pos hε hl]

def prefixAt (f : ℝ → ℝ) (S : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (v c : ℝ) (n : ℕ) :=
  rows (S n) (idx f L v c n)

theorem Tracks.direct (h : Tracks f S L v) (hf : Extrema.Path f) (ha : 0 ≤ a) (c : ℝ) :
    Growth L (fun n => W a (prefixAt f S L v c n)) (Extrema.high f c) := by
  apply h.estimate (c := c) hf ha
  exact fun _ he => (h.span hf he c).mono fun n hn => hn.direct ha (h.start n)

theorem Tracks.reciprocal (h : Tracks f S L v) (hf : Extrema.Path f) (c : ℝ) :
    Growth L (fun n => Q (prefixAt f S L v c n)) (-Extrema.low f c) := by
  apply h.estimate (c := c) hf (le_refl 0)
  intro ε he
  filter_upwards [h.span hf he c] with n hn
  rw [show -Extrema.low f c * L n - ε * L n = -(Extrema.low f c * L n + ε * L n)
    by ring,show -Extrema.low f c * L n + ε * L n = -(Extrema.low f c * L n - ε * L n) by ring,
    mul_neg,mul_neg]
  exact hn.reciprocal le_rfl (h.start n)

assert_kernel_only Tracks.reciprocal
assert_kernel_only Tracks.direct
end TetraStereo.Engine.RingSaddle.Response.Clock
