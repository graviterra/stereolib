import TetraStereo.Engine.RingRotorSplitBiasNewModal

/-! # Square-root curve likelihood and a local score envelope -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

variable {b : ℝ} {ω : BrownianPath}


def curveRoot (b : ℝ) (ω : BrownianPath) (y : ℝ) := exp (curveLog b ω y / 2)
def rootSlope (b : ℝ) (ω : BrownianPath) (y : ℝ) :=
  curveRoot b ω y * (curveScore ω y / 2)

theorem root_prime (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (b : ℝ) (hy : 0 < y) :
    HasDerivAt (curveRoot b ω) (rootSlope b ω y) y :=
  ((curveLog_derivative hs b hy).div_const 2).exp

def envelope (b a : ℝ) (ω : BrownianPath) :=
  √(a/b) * (1/b + a/b * (1/b + |curveScore ω b|))

theorem root_le (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (ho : 0 ≤ shortfall ω) (hb : 0 < b) (hy : y ∈ Icc b a) :
    curveRoot b ω y ≤ √(a/b) := by
  have h := hb.trans_le hy.1
  have ha := h.trans_le hy.2
  have he : switchLap ω y ≤ switchLap ω b :=
    lap_anti (modes_pos _) (modes_sum hs.hasSum).summable (by positivity)
      (by have := hy.1; gcongr)
  apply le_sqrt_of_sq_le
  rw [curveRoot,sq,← exp_add,add_halves,← log_le_log_iff (exp_pos _) (by positivity),
    log_exp,log_div ha.ne' hb.ne',curveLog]
  linarith only [log_le_log (switchLap_pos ω y) he,log_le_log h hy.2,
    mul_nonneg (sub_nonneg.mpr hy.1) ho]

theorem score_le (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (ho : 0 ≤ shortfall ω) (hb : 0 < b) (hy : y ∈ Icc b a) :
    |curveScore ω y| ≤ 1/b + a/b * (1/b + |curveScore ω b|) := by
  have h := hb.trans_le hy.1
  have ha := h.trans_le hy.2
  have hm : 1 ≤ a/b := (one_le_div hb).mpr (hy.1.trans hy.2)
  obtain ⟨h₁,h₂⟩ := curveSlope_control hs hb hy.1
  have h₃ := (curveSlope_control hs hb le_rfl).1
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy.2 hb.le) h₃
  have hu : -curveSlope ω b + shortfall ω ≤ 1/b + |curveScore ω b| := by
    have := neg_le_abs (curveScore ω b)
    unfold curveScore at *
    linarith
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ a/b by positivity)
  have hw := le_mul_of_one_le_left ho hm
  rw [abs_le]
  unfold curveScore at hv ⊢
  constructor
  · linarith only [hv,hw,h₂,hh,show 0 < 1/y by positivity,show 0 < 1/b by positivity]
  · have hi := one_div_le_one_div_of_le hb hy.1
    have hj : 0 ≤ a/b*(1/b+|curveScore ω b|) := by positivity
    unfold curveScore at hj
    linarith only [hi,hj,h₁,ho]

theorem rootSlope_le (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (ho : 0 ≤ shortfall ω) (hb : 0 < b) (hy : y ∈ Icc b a) :
    ‖rootSlope b ω y‖ ≤ envelope b a ω := by
  unfold rootSlope envelope
  rw [norm_mul,norm_div,Real.norm_of_nonneg (show 0 ≤ curveRoot b ω y from (exp_pos _).le),
    norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul (root_le hs ho hb hy)
    ((div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
      (score_le hs ho hb hy)) (by positivity) (sqrt_nonneg _)

assert_kernel_only root_prime
assert_kernel_only rootSlope_le
end TetraStereo.Engine.RingSaddle.Wiener
