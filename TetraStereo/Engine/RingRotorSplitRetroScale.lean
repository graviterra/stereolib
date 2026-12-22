import TetraStereo.Engine.RingRotorSplitRetroBalance

/-! # Separation of occupation and exit horizons -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

def horizon (L : ℝ) := ⌈L^2*√L⌉₊

theorem horizons (hL : 1 ≤ L) :
    0 < horizon L ∧ horizon L ≤ checkpoints L ∧
    L^2*√L ≤ (horizon L:ℝ) ∧ (horizon L:ℝ) ≤ 2*L^2*√L := by
  have hp := zero_lt_one.trans_le hL
  have hs : √L ≤ L := (Real.sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩)
  have hq : 1 ≤ √L := Real.one_le_sqrt.mpr hL
  refine ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_mono ?_,Nat.le_ceil _,?_⟩
  · rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL (n:=2)) hq
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^2*√L)).le.trans (by linarith only [hh])

theorem horizon_small (hv : 0 < v) (hL : 1 ≤ L) {w : ℝ} (hw : v*w ≤ L^2) :
    w / horizon L ≤ 1 / (v*√L) := by
  have hp := zero_lt_one.trans_le hL
  have hn := (horizons hL).1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hw (sqrt_nonneg L), (horizons hL).2.2.1]

variable [IsProbabilityMeasure μ]

theorem Online.survival (H : Online μ ℱ X K v) (hL : 1 ≤ L) :
    v * horizon L * (∫ ω, remainder X L (checkpoints L) ω ∂μ) ≤
      2*(4+K)^2*(1/√L)*L^2 := by
  have hv := H.nondegenerate
  have hk := H.nonneg
  have hp := zero_lt_one.trans_le hL
  have hn := (horizons hL).1
  have hh : (2*L) ∈ Icc (0:ℝ) (4*L) := ⟨by positivity,by linarith⟩
  let z := ∫ ω, remainder X L (checkpoints L) ω ∂μ
  have hz : 0 ≤ z := integral_nonneg (rem_pos X L _)
  have h1 : (checkpoints L:ℝ)*v*z ≤ (4*L+K)^2 := H.toClock.late hh _
  have h2 : L^3*v*z ≤ ((4+K)*L)^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ 4*L+K)
      (show 4*L+K ≤ (4+K)*L by nlinarith only [mul_le_mul_of_nonneg_left hL hk]) 2)
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.le_ceil (L^3)) hv.le) hz) h1
  change v * horizon L * z ≤ _
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (horizons hL).2.2.2 hv.le) hz)
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < √L)]
  linarith only [h2,show v*(2*L^2*√L)*z*√L = 2*L^3*v*z by
    rw [show v*(2*L^2*√L)*z*√L = 2*L^2*v*z*(√L)^2 by ring,sq_sqrt hp.le];ring]

theorem Online.rare (H : Online μ ℱ X K v) (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 < β) (hb' : β < 1) (hd : 0 < δ) (hd' : δ < 1) :
    Tendsto (fun L => μ.real (early X (L-δ*L) (firstCert X a β L) (checkpoints L)))
      atTop (𝓝 0) := by
  have hz : Tendsto (fun L => μ.real (failure X a β (firstCert X a β) L)) atTop (𝓝 0) := by
    simp only [no_failure X ha ha' hb',measureReal_empty]
    exact tendsto_const_nhds
  have hc := H.caught ha ha'.le (cap_ge ha K) hb (H.noise ha) (firstCert X a β)
  rw [show miss X (calibrated X a) a β (firstCert X a β) = failure X a β (firstCert X a β) from funext (miss_eq _ _ _ _)] at hc
  have hh := H.early_zero (H.online_cert ha ha' hb') hc hz
    (show 0 < 1-δ by linarith) (by linarith)
  simpa only [sub_mul,one_mul] using hh

assert_kernel_only Online.survival
assert_kernel_only Online.rare

end TetraStereo.Engine.RingSaddle.Depth
