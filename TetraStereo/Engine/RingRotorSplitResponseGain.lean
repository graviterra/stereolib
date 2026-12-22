import TetraStereo.Engine.RingRotorSplitResponseStable

/-! # From two nearby range levels to the fixed-factor information gain -/
set_option autoImplicit false
noncomputable section
open Real Filter Set Topology
namespace TetraStereo.Engine.RingSaddle.Response.Clock
open Extrema
variable {f : ℝ → ℝ} {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {v c a p q : ℝ}

variable {N : ℕ → Option ℕ}
def block (f : ℝ → ℝ) (S : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (v c p : ℝ) (n : ℕ) :=
  scale (base L c n) (prefixAt f S L v p n)

def atFactor (a : ℝ) (S : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (N : ℕ → Option ℕ)
    (c : ℝ) (n : ℕ) (t : ℝ) := read a (S n) (N n) (t*base L c n)

theorem encloses (hf : Extrema.Path f) (ha : 0 ≤ a) (hn : Long N L v) (c p : ℝ) :
    Encloses a (atFactor a S L N c) (block f S L v c p) := by
  intro t ht
  filter_upwards [hn _ (hf.hit_nonneg p)] with n hh
  have hp : 0 < base L c n := exp_pos _
  have hb := bounds (S := S n) ha (mul_pos ht hp) hh
  rw [block,atFactor,(scale_sums a _ _).1,(scale_sums 0 _ _).2,div_mul_eq_mul_div,div_div,
    mul_comm (base L c n) t,div_div_eq_mul_div]
  exact ⟨hb.1,fun hz => hb.2 ((div_pos_iff_of_pos_right hp).mp hz)⟩

theorem Tracks.pair (h : Tracks f S L v) (hf : Extrema.Path f)
    (ha : 0 ≤ a) (c : ℝ) (hp : 0 ≤ p) :
    (∀ᶠ n in atTop, 0 < W a (block f S L v c p n) ∧ 0 < Q (block f S L v c p n)) ∧
    Growth L (fun n => Q (block f S L v c p n) * W a (block f S L v c p n)) (p-c) := by
  have hw := h.direct hf ha p
  have hq := (h.reciprocal hf p).div (h.base c)
  simp only [block,(scale_sums a _ _).1,(scale_sums 0 _ _).2]
  rw [show p-c = -Extrema.low f p - c + Extrema.high f p by linarith [hf.range_eq hp]]
  exact ⟨hw.pos.and hq.pos,hq.mul hw⟩

theorem Tracks.gain (h : Tracks f S L v) (hf : Extrema.Path f)
    (ha : 0 ≤ a) (hc : 0 < c) (hn : Long N L v) (hw : Window f p c q) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => read a (S n) (N n) (t * Clock.base L c n) /
      read a (S n) (N n) (Clock.base L c n)) atTop (𝓝 (1 + (t-1)*mark f c)) := by
  let u := block f S L v c p
  let w := block f S L v c q
  have hu := encloses (S := S) hf ha hn c p
  have hv := encloses (S := S) hf ha hn c q
  obtain ⟨hp,hp'⟩ := h.pair hf ha c (show 0 ≤ p by linarith [hw.left])
  obtain ⟨hq,hq'⟩ := h.pair hf ha c (hc.trans hw.gt).le
  have h₀ := hp'.vanish h.large (sub_neg.mpr hw.lt)
  have one : Growth L (fun _ => (1:ℝ)) 0 := by
    exact ⟨Eventually.of_forall fun _ => one_pos,by simp⟩
  have h₂ := (one.div hq').vanish h.large (by linarith [hw.gt])
  suffices Tendsto (fun n => atFactor a S L N c n t / atFactor a S L N c n 1)
      atTop (𝓝 (1 + (t-1)*mark f c)) by simpa only [atFactor,one_mul] using this
  rcases mark_cases f c with hm|hm
  · rw [hm,mul_zero,add_zero]
    have h₁ : Tendsto (fun n => W a (w n) / W a (u n)) atTop (𝓝 1) := by
      simpa only [w,u,block,(scale_sums a _ _).1] using h.stableW hf ha hc hw hm
    have h₃ : Tendsto (fun n => 1 / (Q (w n) * W a (u n))) atTop (𝓝 0) := by
      have hz := h₂.mul h₁
      rw [zero_mul] at hz
      apply hz.congr'
      filter_upwards [hp,hq] with n hp₁ hq₁
      change 1 / (Q (w n) * W a (w n)) * (W a (w n) / W a (u n)) = _
      field_simp [show W a (w n) ≠ 0 from hq₁.1.ne']
    have hg {s : ℝ} := low (t := s) hu hv ((hp.and hq).mono fun _ h' => ⟨h'.1.1,h'.2.2⟩) h₀ h₁ h₃
    have hr := (hg ht).div (hg one_pos) one_ne_zero
    rw [div_one] at hr
    exact hr.congr' (hp.mono fun _ h' => div_div_div_cancel_right₀ h'.1.ne' _ _)
  · rw [hm,mul_one,show 1 + (t-1) = t by ring]
    have h₁ : Tendsto (fun n => Q (u n) / Q (w n)) atTop (𝓝 1) := by
      have hz := (h.stableQ hf hc hw hm).inv₀ one_ne_zero
      rw [inv_one] at hz
      apply hz.congr'
      filter_upwards with n
      unfold u w block
      rw [(scale_sums 0 _ _).2,(scale_sums 0 _ _).2,
        div_div_div_cancel_right₀ (show Clock.base L c n ≠ 0 from (exp_pos _).ne'),inv_div]
    have hg {s : ℝ} := high (t := s) hu hv ((hp.and hq).mono fun _ h' => ⟨h'.1.2,h'.2.2,h'.2.1⟩) h₀ h₁ h₂
    exact Response.gain (hp.mono fun _ h' => h'.2.ne') (hg one_pos) (hg ht)

assert_kernel_only Tracks.gain
end TetraStereo.Engine.RingSaddle.Response.Clock
