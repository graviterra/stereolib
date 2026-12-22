import TetraStereo.Engine.RingRotorSplitProfileNewModel
import TetraStereo.Engine.RingRotorSplitProfileNewStability

/-!
# Quantitative level crossing and exclusion of spurious roots

The target level is arbitrary. The two test points are at distance one
on either side of the ideal logit location. The uniqueness conclusion
covers the whole comparison interval, even far from those test points.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse

def offset (d : ℝ) : ℝ := log (d / (1-d)) / 2

variable {x y c a b d δ : ℝ}

theorem logistic_mono (c : ℝ) : Monotone (logistic c) := by
  intro x y h
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add le_rfl (exp_le_exp.mpr (by linarith : -2*(y-c) ≤ -2*(x-c))))

theorem at_offset (c : ℝ) (hd : 0 < d) (hd' : d < 1) :
    logistic c (c + offset d) = d := by
  have hu := sub_pos.mpr hd'
  rw [logistic,add_sub_cancel_left,offset,show -2*(log (d/(1-d))/2) = -log (d/(1-d)) by ring,
    exp_neg,exp_log (by positivity)]
  field_simp
  ring

theorem logistic_bracket (c : ℝ) (hd : 0 < d) (hd' : d < 1) :
    logistic c (c + offset d - 1) ≤ d - d*(1-d)/2 ∧
    d + d*(1-d)/2 ≤ logistic c (c + offset d + 1) := by
  have hu := sub_pos.mpr hd'
  have ht : 2 ≤ exp 2 := by linarith [add_one_le_exp (2:ℝ)]
  have he : 1/exp 2 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ht
  unfold logistic offset
  rw [show -2*(c+log (d/(1-d))/2-1-c) = -log (d/(1-d))+2 by ring,
    show -2*(c+log (d/(1-d))/2+1-c) = -log (d/(1-d))+-2 by ring,
    exp_add,exp_add,exp_neg,exp_neg (2:ℝ),exp_log (by positivity)]
  constructor
  · apply le_trans (one_div_le_one_div_of_le (by positivity)
      (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left ht
        (by positivity : 0 ≤ (d/(1-d))⁻¹))))
    field_simp
    nlinarith [mul_nonneg hd.le (sq_nonneg d),mul_nonneg hu.le hd.le]
  · apply le_trans _ (one_div_le_one_div_of_le (by positivity)
      (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left (show (exp 2)⁻¹ ≤ 1/2 by
        simpa only [one_div] using he) (by positivity : 0 ≤ (d/(1-d))⁻¹))))
    field_simp
    nlinarith [mul_nonneg hd.le (sq_nonneg (1-d))]

private theorem between {z : ℝ} (hz : z ∈ Icc x y)
    (hx : |logistic c x-d| ≤ δ) (hy : |logistic c y-d| ≤ δ) :
    |logistic c z-d| ≤ δ := by
  have h := logistic_mono c
  exact abs_le.mpr ⟨by linarith [h hz.1,(abs_le.mp hx).1],by linarith [h hz.2,(abs_le.mp hy).2]⟩

private theorem logistic_steep (hd : 0 < d) (hd' : d < 1)
    (he : δ ≤ d*(1-d)/4) (hx : |logistic c x-d| ≤ δ) :
    d*(1-d) ≤ deriv (logistic c) x := by
  rw [(logistic_diff c x).deriv]
  have hL : 0 < logistic c x := by unfold logistic; positivity
  have hR : logistic c x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [exp_pos (-2*(x-c))])
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  have hd0 : 0 ≤ δ := (abs_nonneg _).trans hx
  have h1 : 0 ≤ 2-(logistic c x + d) := by linarith
  have h2 : 0 ≤ logistic c x + d := by linarith
  nlinarith only [he,hd0,mul_nonneg h1 (sub_nonneg.mpr ha),
    mul_nonneg h2 (sub_nonneg.mpr hb)]

private theorem locate_aux (hd : 0 < d) (hd' : d < 1) (he : δ ≤ d*(1-d)/4)
    (hxy : x ≤ y) (hx : |logistic c x-d| ≤ δ) (hy : |logistic c y-d| ≤ δ) :
    (y-x)*(d*(1-d)) ≤ logistic c y - logistic c x := by
  rcases hxy.eq_or_lt with rfl|hxy
  · simp
  have hm : Differentiable ℝ (logistic c) := fun t => (logistic_diff _ _).differentiableAt
  obtain ⟨z,hz,h⟩ := exists_deriv_eq_slope _ hxy hm.continuous.continuousOn hm.differentiableOn
  have hs := logistic_steep hd hd' he (between (Ioo_subset_Icc_self hz) hx hy)
  rw [h,le_div_iff₀ (sub_pos.mpr hxy),mul_comm] at hs
  exact hs

theorem unique_crossing {D : Curve} (hd : 0 < d) (hd' : d < 1) (he : δ ≤ d*(1-d)/4)
    (ha : a ≤ c+offset d-1) (hb : c+offset d+1 ≤ b)
    (hc : Continuous D)
    (hf : ∀ x ∈ Icc a b, |D x - logistic c x| ≤ δ)
    (hg : ∀ x ∈ Icc a b, |deriv D x - deriv (logistic c) x| ≤ δ) :
    ∃ x ∈ Icc a b, D x = d ∧ d*(1-d)/2 ≤ deriv D x ∧
      |x - (c + offset d)| ≤ δ/(d*(1-d)) ∧
      ∀ y ∈ Icc a b, D y = d → y = x := by
  have hpos := mul_pos hd (sub_pos.mpr hd')
  have h1 : c+offset d-1 ∈ Icc a b := ⟨ha,by linarith⟩
  have h2 : c+offset d+1 ∈ Icc a b := ⟨by linarith,hb⟩
  have h₁ := (abs_le.mp (hf _ h1)).2
  have h₂ := (abs_le.mp (hf _ h2)).1
  obtain ⟨hl,hr⟩ := logistic_bracket c hd hd'
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc
    (show c+offset d-1 ≤ c+offset d+1 by linarith) hc.continuousOn
      (show d ∈ Icc (D (c+offset d-1)) (D (c+offset d+1)) from ⟨by linarith,by linarith⟩)
  have hx' : x ∈ Icc a b := ⟨ha.trans hx.1,hx.2.trans hb⟩
  have near (z : ℝ) (hz : z ∈ Icc a b) (hz' : D z = d) : |logistic c z-d| ≤ δ := by
    rw [abs_sub_comm,← hz']
    exact hf _ hz
  have steep (z : ℝ) (hz : z ∈ Icc a b) (hz' : |logistic c z-d| ≤ δ) :
      d*(1-d)/2 ≤ deriv D z := by
    linarith only [logistic_steep hd hd' he hz',(abs_le.mp (hg _ hz)).1,he,hpos]
  have nx := near _ hx' hxe
  refine ⟨x,hx',hxe,steep _ hx' nx,?_,?_⟩
  · have nz : |logistic c (c+offset d)-d| ≤ δ := by
      rw [at_offset c hd hd',sub_self,abs_zero]
      exact (abs_nonneg _).trans nx
    rw [le_div_iff₀ hpos]
    rcases le_total x (c+offset d) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      have ht := locate_aux hd hd' he h nx nz
      rw [at_offset c hd hd'] at ht
      exact ht.trans (abs_sub_le_iff.mp nx).2
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have ht := locate_aux hd hd' he h nz nx
      rw [at_offset c hd hd'] at ht
      exact ht.trans (abs_sub_le_iff.mp nx).1
  · intro y hy hye
    have uniq {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
        (hue : D u = d) (hve : D v = d) (hlt : u < v) : False := by
      obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_zero hlt hc.continuousOn (hue.trans hve.symm)
      have hs := steep z ⟨hu.1.trans hz.1.le,hz.2.le.trans hv.2⟩
        (between (Ioo_subset_Icc_self hz) (near u hu hue) (near v hv hve))
      linarith only [hz',hs,hpos]
    exact le_antisymm (le_of_not_gt (uniq hx' hy hxe hye)) (le_of_not_gt (uniq hy hx' hye hxe))

assert_kernel_only unique_crossing
end TetraStereo.Engine.RingSaddle.Profile
end
