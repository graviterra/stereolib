import TetraStereo.Engine.RingRotorSplitResponseWindow

/-! # The sum at the inactive endpoint is stable in relative error -/
set_option autoImplicit false
noncomputable section
open Real Filter Set Topology
namespace TetraStereo.Engine.RingSaddle.Response.Clock
open Extrema
variable {f : ℝ → ℝ} {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {v c a p q : ℝ}

private theorem tail {k j : ℕ} (h : k ≤ j) {F : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hF : ∀ i ∈ Ico k j, 0 ≤ F i ∧ F i ≤ b) :
    0 ≤ (∑ i ∈ Finset.range j, F i) - ∑ i ∈ Finset.range k, F i ∧
    (∑ i ∈ Finset.range j, F i) - ∑ i ∈ Finset.range k, F i ≤ j*b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have hm (i) (hi : i ∈ Finset.range d) := hF (k+i)
    ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (Finset.mem_range.mp hi) _⟩
  rw [Finset.sum_range_add,add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg (fun i hi => (hm i hi).1),?_⟩
  refine (Finset.sum_le_sum (g := fun _ => b) fun i hi => (hm i hi).2).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left d k) hb

private theorem stable {X Y Z : ℕ → ℝ} {x z : ℝ} (hl : Tendsto L atTop atTop)
    (hx : Growth L X x) (hz : Growth L Z z) (hg : z < x)
    (hb : ∀ᶠ n in atTop, 0 ≤ Y n - X n ∧ Y n - X n ≤ Z n) :
    Tendsto (fun n => Y n / X n) atTop (𝓝 1) := by
  have ht := ((hz.div hx).vanish hl (sub_neg.mpr hg)).add_const 1
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hx.pos,hb] with n hn hh
    exact (one_le_div hn).mpr (sub_nonneg.mp hh.1)
  · filter_upwards [hx.pos,hb] with n hn hh
    rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',one_mul]
    exact sub_le_iff_le_add.mp hh.2

theorem Tracks.stableW (h : Tracks f S L v) (hf : Extrema.Path f)
    (ha : 0 ≤ a) (hc : 0 < c) (hw : Window f p c q) (hm : mark f c = 0) :
    Tendsto (fun n => W a (prefixAt f S L v q n) / W a (prefixAt f S L v p n))
      atTop (𝓝 1) := by
  let b := f (hit f c) + c/4
  have he := hf.endpoint hc
  rw [hm] at he
  refine stable h.large (h.direct hf ha p) ((h.charge hf ha q).mul (h.base b)) ?_ ?_
  · have hp := hw.left
    dsimp only [b]
    linarith [hf.range_eq (show 0 ≤ p by linarith),hf.range_eq hc.le,hf.low_anti hw.lt.le]
  filter_upwards [h.between hf hc hw] with n hn
  have hb (i) (hi : i ∈ Icc (idx f L v p n) (idx f L v q n)) : exp (S n i) ≤ exp (b * L n) := by
    rw [exp_le_exp,← div_le_iff₀ (h.scale n)]
    exact sub_le_iff_le_add'.mp (abs_le.mp (hn.2 i hi)).2
  simp only [prefixAt,(sums (h.start n) a _).1,Clock.charge,Clock.base,mul_assoc,
    two_mul (b * L n),exp_add,← sq (exp _),← mul_pow]
  apply tail hn.1 (sq_nonneg _)
  intro i hi
  rw [add_mul,one_mul]
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (by positivity)
    (add_le_add (hb (i+1) ⟨hi.1.trans (Nat.le_succ _),hi.2⟩)
      (mul_le_mul_of_nonneg_left (hb i ⟨hi.1,hi.2.le⟩) ha)) _⟩

theorem Tracks.stableQ (h : Tracks f S L v) (hf : Extrema.Path f)
    (hc : 0 < c) (hw : Window f p c q) (hm : mark f c = 1) :
    Tendsto (fun n => Q (prefixAt f S L v q n) / Q (prefixAt f S L v p n))
      atTop (𝓝 1) := by
  let b := -f (hit f c) + c/4
  have he := hf.endpoint hc
  rw [hm] at he
  refine stable h.large (h.reciprocal hf p) ((h.charge hf le_rfl q).mul (h.base b)) ?_ ?_
  · have hp := hw.left
    dsimp only [b]
    linarith [hf.range_eq (show 0 ≤ p by linarith),hf.high_mono hw.lt.le]
  filter_upwards [h.between hf hc hw] with n hn
  simp only [prefixAt,(sums (h.start n) 0 _).2,Clock.charge,add_zero,one_pow,mul_one,Clock.base]
  apply tail hn.1 (exp_pos _).le
  intro i hi
  refine ⟨(exp_pos _).le,exp_le_exp.mpr ?_⟩
  have hz : -S n (i+1) / L n ≤ b := by
    rw [neg_div]
    unfold b
    linarith [(abs_le.mp (hn.2 (i+1) ⟨hi.1.trans (Nat.le_succ _),hi.2⟩)).1]
  linarith only [(div_le_iff₀ (h.scale n)).mp hz]

assert_kernel_only Tracks.stableW
assert_kernel_only Tracks.stableQ
end TetraStereo.Engine.RingSaddle.Response.Clock
