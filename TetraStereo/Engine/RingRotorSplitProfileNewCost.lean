import TetraStereo.Engine.RingRotorSplitProfileNewMarked

/-!
# From the two costs to a finite-error prediction at the measured root
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse

def cost (up : Bool) (P R s : ℝ) :=
  if up then P + exp (2*s)/R else (P⁻¹ + (exp (2*s)/R)⁻¹)⁻¹

def gain (up : Bool) (k : ℝ) :=
  if up then (1+k^2)/2 else 2*k^2/(1+k^2)

variable {P R k a b c m ε h r : ℝ} {K : Curve} {up : Bool}

theorem cost_eq (up : Bool) (hP : 0 < P) (hR : 0 < R) (s : ℝ) :
    cost up P R s = P * model up (log (P*R)/2) (exp (-2*s)) := by
  have hv : 0 < P*R := mul_pos hP hR
  cases up
  · simp only [cost,model,Bool.false_eq_true,if_false,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      exp_log hv,neg_mul,exp_neg]
    field_simp
  · simp only [cost,model,if_true,neg_mul,exp_neg,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      exp_log hv]
    field_simp

private theorem log_near {x : ℝ} (hx : |x-1| ≤ ε) (he : ε ≤ 1/2) :
    |log x / 2| ≤ ε := by
  have he' := (abs_nonneg _).trans hx
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hp : 0 < x := by linarith
  have hi := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hi
  have hb : x⁻¹ ≤ 1 + 2*ε := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg he' (by linarith : 0 ≤ x-1/2)]
  exact abs_le.mpr ⟨by linarith,by linarith [log_le_sub_one_of_pos hp]⟩

theorem of_cost (hP : 0 < P) (hR : 0 < R) (he : ε ≤ 1/2)
    (hm : ∀ s ∈ Icc a b, |K (exp (-2*s))/cost up P R s - 1| ≤ ε) :
    Matches K up (log (P*R)/2) (log P/2) a b ε := by
  intro s hs
  have ht := hm s hs
  rw [cost_eq up hP hR] at ht
  have hu := model_pos up (log (P*R)/2) _ (exp_pos (-2*s))
  have hv := mul_pos hP hu
  have hp : 0 < K (exp (-2*s)) := by
    rw [← div_pos_iff_of_pos_right hv]
    linarith [abs_le.mp ht]
  have hl := log_near ht he
  rw [log_div hp.ne' hv.ne',log_mul hP.ne' hu.ne'] at hl
  unfold energy
  convert hl using 2
  ring

theorem gain_eq (up : Bool) (c : ℝ) (hk : 0 < k) :
    gain up k = model up c (exp (-2*(c+log k))) / model up c (exp (-2*c)) := by
  rw [show -2*(c+log k) = -2*c - 2*log k by ring,exp_sub,two_mul,exp_add,exp_log hk]
  cases up <;> simp only [model,gain,Bool.false_eq_true,if_true,if_false,neg_mul,exp_neg] <;>
    field_simp <;> ring

private theorem lipschitz (up : Bool) (c x y : ℝ) :
    |energy (model up c) x-energy (model up c) y| ≤ |x-y| := by
  have hd := model_charted up c
  have ht := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := energy (model up c)) (fun z _ => (hd.analytic z).differentiableAt) (C := 1)
    (fun z _ => by
      rw [Real.norm_eq_abs,← slope,model_slope]
      have hu : logistic c z ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_right (exp_pos _).le)
      have hl : 0 < logistic c z := by unfold logistic; positivity
      cases up <;> simp only [oriented,Bool.false_eq_true,if_true,if_false] <;>
        exact abs_le.mpr ⟨by linarith,by linarith⟩)
    (mem_univ y) (mem_univ x)
  simpa using ht

theorem Matches.gain_error (hc : Matches K up c m a b ε) (hs : Source K)
    (hk : 0 < k) (hr : r ∈ Icc a b) (ht : r+log k ∈ Icc a b) :
    |log (K (exp (-2*(r+log k))) / K (exp (-2*r))) - log (gain up k)| ≤
      4*(ε+|r-c|) := by
  have hx := lipschitz up c (r+log k) (c+log k)
  rw [add_sub_add_right_eq_sub] at hx
  have hy := lipschitz up c r c
  have hu := hc _ hr
  have hv := hc _ ht
  rw [gain_eq up c hk,log_div (hs.pos _ (exp_pos _)).ne' (hs.pos _ (exp_pos _)).ne',
    log_div (model_pos _ _ _ (exp_pos _)).ne' (model_pos _ _ _ (exp_pos _)).ne']
  unfold energy at hx hy hu hv
  exact abs_le.mpr ⟨by linarith [abs_le.mp hx,abs_le.mp hy,abs_le.mp hu,abs_le.mp hv],
    by linarith [abs_le.mp hx,abs_le.mp hy,abs_le.mp hu,abs_le.mp hv]⟩

/-- The log gain at the actual halfway point. Inputs involve only the two
local costs, the uniform relative error and the window geometry. -/
theorem halfway (hs : Source K) (hP : 0 < P) (hR : 0 < R)
    (hh : 0 < h) (hh' : h ≤ 1) (he : h^4 ≤ 1/2) (ht : tolerance h ≤ 1/16)
    (ha : a ≤ log (P*R)/2-1) (hb : log (P*R)/2+1 ≤ b)
    (hm : ∀ s ∈ Icc a (b+2), |K (exp (-2*s))/cost up P R s - 1| ≤ h^4) :
    ∃ r ∈ Icc a b, slope K r = 1/2 ∧
      1/8 ≤ (if up then deriv (slope K) r else -deriv (slope K) r) ∧
      |r - log (P*R)/2| ≤ 4*tolerance h ∧
      (∀ y ∈ Icc a b, slope K y = 1/2 → y = r) ∧
      ∀ k : ℝ, 0 < k → r+log k ∈ Icc a (b+2) →
        |log (K (exp (-2*(r+log k))) / K (exp (-2*r))) - log (gain up k)| ≤
          4*(h^4+4*tolerance h) := by
  have hc := of_cost hP hR he hm
  obtain ⟨x,hx,hd,hv,hc',hu⟩ := hc.half hs hh hh' ht ha hb
  refine ⟨x,hx,hd,hv,hc',hu,?_⟩
  intro k hk hr
  exact (hc.gain_error hs hk ⟨hx.1,by linarith [hx.2]⟩ hr).trans (by linarith)

assert_kernel_only halfway
assert_kernel_only of_cost
assert_kernel_only Matches.gain_error
end TetraStereo.Engine.RingSaddle.Profile
end
