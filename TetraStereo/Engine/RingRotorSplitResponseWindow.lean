import TetraStereo.Engine.RingRotorSplitResponseGrowth

/-! # Local control between two attained ranges straddling the target -/
set_option autoImplicit false
noncomputable section
open Real Filter Set Topology
namespace TetraStereo.Engine.RingSaddle.Response.Clock
open Extrema
variable {f : ℝ → ℝ} {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {v c a p q : ℝ}

structure Window (f : ℝ → ℝ) (p c q : ℝ) : Prop where
  left : c - c/8 < p
  lt : p < c
  gt : c < q
  near : ∀ t ∈ Icc (hit f p) (hit f q), |f t - f (hit f c)| < c/8

theorem window_exists (hf : Extrema.Path f) (hc : 0 < c)
    (hd : ∀ δ > 0, ∃ d > c, hit f d < hit f c + δ) :
    ∃ p q, Window f p c q := by
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp (hf.cont.continuousAt (x := hit f c))
    (c/8) (by positivity)
  obtain ⟨q,hq,hq'⟩ := hd _ hδ
  obtain ⟨p,⟨hp,hp'⟩,hp''⟩ := (((hf.hit_left hc).eventually
    (lt_mem_nhds (show hit f c - δ < hit f c by linarith))).and
    (mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show c - c/8 < c by linarith)))).and
    (self_mem_nhdsWithin (a := c) (s := Iio c)) |>.exists
  refine ⟨p,q,hp',hp'',hq,?_⟩
  intro t ht
  rw [← Real.dist_eq]
  apply he
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [ht.1,ht.2]

theorem Tracks.between (h : Tracks f S L v) (hf : Extrema.Path f)
    (hc : 0 < c) (hw : Window f p c q) :
    ∀ᶠ n in atTop, idx f L v p n ≤ idx f L v q n ∧
    ∀ i ∈ Icc (idx f L v p n) (idx f L v q n),
      |S n i / L n - f (hit f c)| ≤ c/4 := by
  have hm := hf.hit_mono (hw.lt.trans hw.gt).le
  filter_upwards [h.near hf.cont (hf.hit_nonneg q) (show 0 < c/8 by positivity)] with n hn
  let r := rate (L n) v
  have hr : 0 < r := h.speed n
  refine ⟨Nat.succ_le_succ (Nat.floor_mono (mul_le_mul_of_nonneg_right hm hr.le)),?_⟩
  intro i hi
  let t := min ((i:ℝ)/r) (hit f q)
  have ht : t ∈ Icc (hit f p) (hit f q) := by
    refine ⟨le_min ((le_div_iff₀ hr).mpr ?_) hm,min_le_right _ _⟩
    exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hi.1)
  have hb : (i:ℝ) ≤ hit f q * r + 1 := by
    have hz : (i : ℝ) ≤ ⌊hit f q*r⌋₊ + (1:ℝ) := by exact_mod_cast hi.2
    exact hz.trans (add_le_add_left (Nat.floor_le (mul_nonneg (hf.hit_nonneg q) hr.le)) _)
  have hn' := hn t ⟨(hf.hit_nonneg p).trans ht.1,ht.2⟩ i
    ((le_div_iff₀ hr).mp (min_le_left _ _)) (by
      change (i:ℝ) ≤ min ((i:ℝ)/r) (hit f q) * r + 1
      rcases le_total ((i:ℝ)/r) (hit f q) with hh|hh
      · rw [min_eq_left hh,div_mul_cancel₀ _ hr.ne']; linarith
      · rwa [min_eq_right hh])
  exact (abs_sub_le _ (f t) _).trans (by linarith [hw.near t ht])

assert_kernel_only window_exists
assert_kernel_only Tracks.between
end TetraStereo.Engine.RingSaddle.Response.Clock
