import TetraStereo.Engine.RingRotorSplitAngularPulse

/-! # Local convergence of the angular integral near any strict switch -/
set_option autoImplicit false
noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock
variable {K : ℕ → Curve} {L C : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v δ : ℝ} {f : ℝ → ℝ}

open Spectral.Experiment (idealPace ideal_cont)
theorem TurnAt.length (hr : TurnAt f z) (ha : 0 < α)
    (ht : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) (ha' : l < z) (hb' : z < h) :
    ∃ x y, l < x ∧ x < z ∧ z < y ∧ y < h ∧ lengthLimit (response ha S N) L x y 1 := by
  obtain ⟨up,U,W,T,a,b,c,p,q,r,hu,hw,hk,hx,hy,hz,hs⟩ := hr
  obtain ⟨j,k,hj,hk',d,hd,hh⟩ := hs.path ht hf hN ha.le hu hw hk hx hy hz
  have h₁ := hx.rates ht hf le_rfl hu ha.le
  rw [cut_zero] at h₁
  let P := switchPatch up (cut L v U) (cut L v W) (cut L v T) j k L
  let C := fun n => (P n).center α (S n)
  have hc : Tendsto (fun n => C n/L n) atTop (𝓝 z) := hs.center h₁ (hy.rates ht hf hu.le hw ha.le) (cut L v T) j k
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hj ha')
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hk' hb')
  obtain ⟨hxl,hxa⟩ := max_lt_iff.mp hx
  obtain ⟨hyh,hyb⟩ := lt_min_iff.mp hy'
  refine ⟨x,y,hxa,hx',hy,hyb,?_⟩
  let J := fun n => ∫ s in x*L n..y*L n, idealPace (C n) s
  let A := fun n => ∫ s in x*L n..y*L n, angular (response ha S N n) s
  have he := decay hd ht.large
  have h₄ : Tendsto (fun n => exp (-d*L n)^4) atTop (𝓝 0) := by simpa using he.pow 4
  have hl' : Tendsto (fun n => A n - J n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (vanishing_pace hd ht.large x y)
    filter_upwards [hh 1 one_pos,first_covered hN,he.eventually (gt_mem_nhds one_pos),
      h₄.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hv hn hε hs'
    obtain ⟨h₁,h₂⟩ := regular ha (S n) hn
    have hm : Matches (response ha S N n) up (C n) ((P n).level α (S n))
        (x*L n) (y*L n+2) (exp (-d*L n)^4) := by
      intro s hm
      exact hv.1.matching ha (ht.start n) hs'.le s
        ⟨(mul_le_mul_of_nonneg_right hxl.le (ht.scale n).le).trans hm.1,
        hm.2.trans (add_le_add (mul_le_mul_of_nonneg_right hyh.le (ht.scale n).le) le_rfl)⟩
    have hxy := mul_le_mul_of_nonneg_right (hx'.trans hy).le (ht.scale n).le
    unfold A J response
    rw [← intervalIntegral.integral_sub (angular_cont h₂ |>.intervalIntegrable _ _)
      ((ideal_cont (C n)).intervalIntegrable _ _),mul_comm (_ - _),← abs_of_nonneg (sub_nonneg.mpr hxy)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht'
    rw [uIoc_of_le hxy] at ht'
    rw [Real.norm_eq_abs]
    exact angular_error h₂ h₁ hm (exp_pos _) hε.le t ⟨ht'.1.le,ht'.2⟩
  have hu' := hl'.add (ideal_length ht.large hx' hy hc)
  unfold lengthLimit
  rw [Nat.cast_one]
  simpa only [J,A,zero_add,sub_add_cancel] using hu'

assert_kernel_only TurnAt.length
end TetraStereo.Engine.RingSaddle.Profile.Block
