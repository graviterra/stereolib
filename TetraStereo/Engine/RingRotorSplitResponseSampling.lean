import TetraStereo.Engine.RingRotorSplitResponseSandwich

/-! # Sampling a locally uniformly converging family at its two record times -/
set_option autoImplicit false
noncomputable section
open Filter Real Set Topology
namespace TetraStereo.Engine.RingSaddle.Response.Clock
open Extrema

def rate (L v : ℝ) := L^2/v
def lengthAt (L v T : ℝ) : ℕ := ⌊T * rate L v⌋₊ + 1

variable {f : ℝ → ℝ} {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {v T c a : ℝ}

/-- Convergence on the grid alone suffices. No assumptions on increments
or on a specific interpolation between grid points are needed. -/
structure Tracks (f : ℝ → ℝ) (S : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (v : ℝ) : Prop where
  pos : 0 < v
  large : Tendsto L atTop atTop
  scale : ∀ n, 0 < L n
  start : ∀ n, S n 0 = 0
  grid : ∀ T ≥ 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i : ℕ, (i : ℝ) / rate (L n) v ≤ T →
    |S n i / L n - f (i / rate (L n) v)| < ε

theorem Tracks.speed (h : Tracks f S L v) (n : ℕ) : 0 < rate (L n) v :=
  div_pos (pow_pos (h.scale n) 2) h.pos

theorem Tracks.near (h : Tracks f S L v) (hf : Continuous f)
    (ht : 0 ≤ T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ i : ℕ,
      t * rate (L n) v ≤ i → (i : ℝ) ≤ t * rate (L n) v + 1 →
      |S n i / L n - f t| ≤ ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0:ℝ) (T+1)) hf.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos he)
  have hr : Tendsto (fun n => rate (L n) v) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h.large).atTop_div_const h.pos
  filter_upwards [h.grid (T+1) (by linarith) (ε/2) (half_pos he),
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hr).eventually
      (gt_mem_nhds (lt_min hδ one_pos))] with n hn hx
  intro t hT i h₁ h₂
  have hp := h.speed n
  have h₃ := (le_div_iff₀ hp).mpr h₁
  have h₄ : (i : ℝ) / rate (L n) v ≤ t + 1 / rate (L n) v := by
    rwa [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  obtain ⟨hd',h1⟩ := lt_min_iff.mp hx
  have hi : (i : ℝ) / rate (L n) v ≤ T + 1 := h₄.trans (add_le_add hT.2 h1.le)
  have hz := hd (x := (i:ℝ)/rate (L n) v) ⟨hT.1.trans h₃,hi⟩
    (y := t) ⟨hT.1, by linarith [hT.2]⟩ (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h₃)]
      exact (sub_le_iff_le_add'.mpr h₄).trans_lt hd')
  rw [Real.dist_eq] at hz
  exact (abs_sub_le _ (f (i / rate (L n) v)) _).trans (by linarith [hn i hi])

theorem Tracks.span (h : Tracks f S L v) (hf : Extrema.Path f)
    {ε : ℝ} (he : 0 < ε) (c : ℝ) :
    ∀ᶠ n in atTop, Span (S n) (lengthAt (L n) v (hit f c))
      (Extrema.high f c * L n) (Extrema.low f c * L n) (ε * L n) := by
  filter_upwards [h.near hf.cont (hf.hit_nonneg c) he] with n hn
  let r := rate (L n) v
  have hr : 0 < r := h.speed n
  have hl := h.scale n
  have near (t : ℝ) (ht : t ∈ Icc 0 (hit f c)) :
      ∃ i < lengthAt (L n) v (hit f c), |S n (i+1)/L n - f t| ≤ ε := by
    refine ⟨⌊t*r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right ht.2 hr.le)),
      hn _ ht _ ?_ ?_⟩
    · push_cast
      exact (Nat.lt_floor_add_one _).le
    · push_cast
      exact add_le_add_left (Nat.floor_le (mul_nonneg ht.1 hr.le)) _
  constructor
  · intro i hi
    let t := min (i/r) (hit f c)
    have ht : t ∈ Icc 0 (hit f c) :=
      ⟨le_min (by positivity) (hf.hit_nonneg c),min_le_right _ _⟩
    have hb : (i:ℝ) ≤ hit f c * r + 1 := by
      have hz : (i : ℝ) ≤ ⌊hit f c*r⌋₊ + (1:ℝ) := by exact_mod_cast hi
      exact hz.trans (add_le_add_left (Nat.floor_le (mul_nonneg (hf.hit_nonneg c) hr.le)) _)
    have hn' := hn t ht i ((le_div_iff₀ hr).mp (min_le_left _ _)) (by
      change (i:ℝ) ≤ min ((i:ℝ)/r) (hit f c) * r + 1
      rcases le_total ((i:ℝ)/r) (hit f c) with hh|hh
      · rw [min_eq_left hh,div_mul_cancel₀ _ hr.ne']; linarith
      · rwa [min_eq_right hh])
    obtain ⟨hx,hy⟩ := abs_le.mp hn'
    rw [← sub_mul,← add_mul]
    exact ⟨(le_div_iff₀ hl).mp (by linarith [hf.low_le ht]),
      (div_le_iff₀ hl).mp (by linarith [hf.le_high ht])⟩
  · obtain ⟨t,ht,heq⟩ := hf.high_attained c
    obtain ⟨i,hi,hi'⟩ := near _ ht
    refine ⟨i,hi,?_⟩
    rw [← sub_mul, ← le_div_iff₀ hl]
    linarith [(abs_le.mp hi').1]
  · obtain ⟨t,ht,heq⟩ := hf.low_attained c
    obtain ⟨i,hi,hi'⟩ := near _ ht
    refine ⟨i,hi,?_⟩
    rw [← add_mul, ← div_le_iff₀ hl]
    linarith [(abs_le.mp hi').2]

assert_kernel_only Tracks.span
end TetraStereo.Engine.RingSaddle.Response.Clock
