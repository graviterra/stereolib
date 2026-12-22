import TetraStereo.Engine.RingRotorSplitRetroScale

/-! # Explicit error after rescaling a bounded stopping window -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

def loss (K v e L : ℝ) :=
  2*e + 3*(1/(v*√L)) + 6*(4+K)^2*(1/√L) + (11*K+K^3/v)/L

theorem bill_error (hL : 1 ≤ L) (hv : 0 < v) (hd : 0 < δ) (hr : 0 < L-δ*L)
    {w p : ℝ} (hw : v*w ≤ L^2) (hw' : 0 ≤ w) (hp : 0 ≤ p)
    (hb : (L-δ*L)^2 ≤ (2*v+(L-δ*L)^2/horizon L)*w + (L-δ*L)^2*p) :
    L^2 - 2*δ*L^2 ≤ 2*v*w + L^2*(1/(v*√L)+p) := by
  have hh := zero_lt_one.trans_le hL
  have hx := horizon_small hv hL hw
  have hy := pow_le_pow_left₀ hr.le (show L-δ*L ≤ L by nlinarith) 2
  rw [add_mul,div_mul_eq_mul_div,mul_div_assoc] at hb
  have hm : 0 ≤ w / horizon L := by positivity
  have he := mul_le_mul hy hx hm (sq_nonneg L)
  have hg := mul_le_mul_of_nonneg_right hy hp
  linarith only [hb,he,hg,sq_nonneg (δ*L)]

set_option maxHeartbeats 450000 in
theorem scaled_error (hL : 1 ≤ L) (hk : 0 ≤ K) (hk' : K ≤ L) (hv : 0 < v)
    (hd : 0 < δ) (hr : 0 < L-δ*L) {w t u e p z : ℝ}
    (hw : v*w ≤ L^2) (hw' : 0 ≤ w) (hp : 0 ≤ p) (he : p ≤ e+1/(v*√L))
    (hb : (L-δ*L)^2 ≤ (2*v+(L-δ*L)^2/horizon L)*w + (L-δ*L)^2*p)
    (hz : v * horizon L * z ≤ 2*(4+K)^2*(1/√L)*L^2)
    (hx : |3*v*L*u - 2*v*L*t| ≤
      2*v*L*(t-w) + 3*v*((δ*L+K)*w + horizon L*(L*z)) +
        (K^3*w + 2*K*(L-δ*L+K)^2+(L-δ*L)^3*p) + v*(δ*L)*w) :
    |3*(v*u/L^2)-2*(v*t/L^2)| ≤
      2*(v*t/L^2)-1 + 6*δ + loss K v e L := by
  have hl := zero_lt_one.trans_le hL
  have h1 := mul_le_mul_of_nonneg_left (bill_error hL hv hd hr hw hw' hp hb) hl.le
  have h2 := mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*δ*L+3*K by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show w ≤ L^2/v by
      rw [le_div_iff₀ hv,mul_comm]; exact hw) (pow_nonneg hk 3)
  have h4 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ L-δ*L+K by positivity)
      (show L-δ*L+K ≤ 2*L by nlinarith) 2) hk
  have h5 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hr.le (show L-δ*L ≤ L by nlinarith) 3) hp
  have h6 := mul_le_mul_of_nonneg_left he (pow_nonneg hl.le 3)
  have h7 := mul_le_mul_of_nonneg_left hz hl.le
  have hh : |3*v*L*u - 2*v*L*t| ≤
       (2*(v*t/L^2)-1 + 6*δ + loss K v e L)*L^3 := by
    unfold loss
    have hdiv : K^3*(L^2/v) = K^3/v*L^2 := by ring
    rw [hdiv] at h3
    have hdiv' : 2*(v*t/L^2)*L^3 = 2*v*t*L := by field_simp
    have hdv : (11*K+K^3/v)/L * L^3 = (11*K+K^3/v)*L^2 := by
      rw [show L^3=L*L^2 by ring,← mul_assoc,div_mul_cancel₀ _ hl.ne']
    linarith only [hx,h1,h2,h3,h4,h5,h6,h7,hdiv',hdv]
  rw [show 3*(v*u/L^2)-2*(v*t/L^2)=(3*v*L*u - 2*v*L*t)/L^3 by field_simp,
    abs_div,abs_of_pos (pow_pos hl 3)]
  exact (div_le_iff₀ (pow_pos hl 3)).mpr hh

assert_kernel_only scaled_error

end TetraStereo.Engine.RingSaddle.Depth
