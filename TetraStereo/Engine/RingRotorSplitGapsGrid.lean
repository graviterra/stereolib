import TetraStereo.Engine.RingRotorSplitGapsSamples
import TetraStereo.Engine.RingRotorSplitResponseSampling

/-! # Rounding arbitrary closed intervals to integer clock indices -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

open Response.Clock
variable {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
  {α v U T a p ε : ℝ}

def cut (L : ℕ → ℝ) (v t : ℝ) (n : ℕ) := ⌊t * rate (L n) v⌋₊

theorem cut_order (h : Tracks f S L v) (hu : 0 ≤ U) (ht : U < T) :
    ∀ᶠ n in atTop, cut L v U n < cut L v T n := by
  have hr : Tendsto (fun n => rate (L n) v) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h.large).atTop_div_const h.pos
  filter_upwards [(hr.const_mul_atTop (sub_pos.mpr ht)).eventually (eventually_ge_atTop 1)]
    with n hn
  have hp := h.speed n
  have hd : (cut L v U n : ℝ)+1 ≤ T*rate (L n) v := by
    change 1 ≤ (T-U)*rate (L n) v at hn
    unfold cut
    linarith [Nat.floor_le (mul_nonneg hu hp.le)]
  apply Nat.le_floor
  push_cast
  exact hd

theorem grid_near (h : Tracks f S L v) (hf : Continuous f) (ht : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ i : ℕ,
      (i:ℝ) ≤ T * rate (L n) v →
      t * rate (L n) v ≤ i + (1:ℝ) → (i : ℝ) ≤ t * rate (L n) v + 1 →
      |S n i / L n - f t| ≤ ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0:ℝ) T) hf.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos he)
  have hr : Tendsto (fun n => rate (L n) v) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h.large).atTop_div_const h.pos
  filter_upwards [h.grid T ht (ε/2) (half_pos he),
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hr).eventually (gt_mem_nhds hδ)] with n hn hx
  intro t hT i hi h₁ h₂
  have hp := h.speed n
  have hup := (div_le_iff₀ hp).mpr hi
  have hz := hd (x := (i:ℝ)/rate (L n) v) ⟨by positivity,hup⟩ (y := t) hT (by
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ?_ hx
    rw [abs_le,← neg_div]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      linarith
    · rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      linarith)
  rw [Real.dist_eq] at hz
  exact (abs_sub_le _ (f (i / rate (L n) v)) _).trans (by linarith [hn i hup])

assert_kernel_only grid_near

end TetraStereo.Engine.RingSaddle.Profile.Block
