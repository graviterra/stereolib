import TetraStereo.Engine.RingRotorSplitDepthNewCalibrated

/-! # Sufficient width for the original unshifted certificate -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

open Mirror
variable {β t c : ℝ}

theorem enough {x y d g : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hb : 0 < β) (hb' : β < 1) (hc : 0 < c) (hx : c ≤ x) (hy : 0 ≤ y)
    (hg : g = t*(1/t+d^2-(x+d)*(y+d)))
    (hs : g ≤ (1-β)*c/(c+d)) (hu : 0 < (1/t+d^2)/(y+d)-d) :
    β ≤ x/((1/t+d^2)/(y+d)-d) := by
  have hi := (le_div_iff₀ (by positivity : 0 < c+d)).mp hs
  have hb1 : g ≤ 1-β := by
    apply le_of_mul_le_mul_right _ (show 0 < c+d by positivity)
    nlinarith only [hi,mul_nonneg (sub_nonneg.mpr hb'.le) hd.le]
  have he : g = 1 - t*x*(y+d) - t*d*y := by
    rw [hg]
    field_simp
    ring
  have hz : c*(1-g) ≤ (c+d)*(t*x*(y+d)) := by
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ t*d*y by positivity),
      show 0 ≤ t*x*d^2 by have := hc.trans_le hx; positivity]
  have hw : β*g ≤ (1-β)*(t*x*(y+d)) := by
    apply le_of_mul_le_mul_left _ (show 0 < c+d by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hi hb.le,
      mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hb'.le),
      mul_le_mul_of_nonneg_left (show β ≤ 1-g by linarith) (show 0 ≤ (1-β)*c by
        exact mul_nonneg (sub_nonneg.mpr hb'.le) hc.le)]
  rw [le_div_iff₀ hu]
  have hp : 0 < t*(y+d) := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [hg] at hw
  field_simp at hw ⊢
  nlinarith only [hw]

def floorJ (K a : ℝ) := (exp (-K))^2 / (1 + cap a K)

theorem floor_pos (ha : 0 ≤ a) (K : ℝ) : 0 < floorJ K a := by
  unfold floorJ
  have h := zero_lt_one.trans_le (cap_ge ha K)
  positivity

omit [MeasurableSpace Ω] in
theorem floor_score (ha : 0 ≤ a) (hL : 0 < L) {ω : Ω} (hw : ∀ i, |X i ω| ≤ K)
    {n : ℕ} (hn : 0 < n) : floorJ K a ≤ score X a L n ω := by
  have hr : ∀ i, 0 < listRatio X ω i := fun i => exp_pos _
  refine le_trans ?_ (increasing ha (exp_pos _) hr (show 1 ≤ n from hn))
  have hc := zero_lt_one.trans_le (cap_ge ha K)
  let t := exp (-(2*L))
  let u := exp (X 0 ω)
  have ht : 0 < t := exp_pos _
  have hu : 0 < u := exp_pos _
  have he := epos ha ht hu
  have hg : t*weight a u ≤ cap a K := by
    have hm : t ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact (mul_le_of_le_one_left (by unfold weight; positivity) hm).trans
      (weight_cap ha (abs_le.mp (hw 0)).2)
  change floorJ K a ≤ Bridge.step a (t*weight a u) u 0
  simp only [Bridge.step, mul_zero, add_zero,floorJ]
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (exp_pos _).le ((exp_le_exp.mpr
    (abs_le.mp (hw 0)).1).trans (le_add_of_nonneg_right ha)) 2)
    (by positivity) (by linarith)

assert_kernel_only enough
assert_kernel_only floor_score
end TetraStereo.Engine.RingSaddle.Depth
