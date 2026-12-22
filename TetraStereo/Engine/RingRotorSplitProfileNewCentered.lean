import TetraStereo.Engine.RingRotorSplitProfileNewPassage

/-!
# Passage widths and profiles centered at the actual root
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse

variable {K : Curve} {up : Bool} {c a b h d m : ℝ}

theorem Matches.recenter (n : ℕ) (hc : Matches K up c m a b (h^(2^(n+1)))) (hk : Source K)
    (hh : 0 < h) (hh' : h ≤ 1) {r x : ℝ} (ha : a ≤ r+x) (hb : r+x+(n+1:ℕ) ≤ b) :
    |iteratedDeriv n (fun y => slope K (r+y)) x - iteratedDeriv n (oriented up 0) x| ≤
      loss (n+1) * h + cap (n+2) * |r-c| := by
  have hn := hc.all_orders n hk hh hh' ha hb
  have ht := model_charted up c
  have he : oriented up 0 = fun y => oriented up c (c+y) := by
    funext y
    simp [oriented,logistic]
  rw [he,iteratedDeriv_comp_const_add,iteratedDeriv_comp_const_add]
  refine (abs_sub_le _ _ _).trans (add_le_add hn ?_)
  rw [← model_slope, slope,← iteratedDeriv_succ']
  have hf (y : ℝ) := (analytic_iterate (ht.analytic y) (n+1)).differentiableAt
  have hl := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := iteratedDeriv (n+1) (energy (model up c))) (fun y _ => hf y)
    (C := cap (n+2)) (fun y _ => by
      rw [Real.norm_eq_abs,← iteratedDeriv_succ]
      exact ht.bound y (by omega)) (mem_univ (c+x)) (mem_univ (r+x))
  simpa only [Real.norm_eq_abs,add_sub_add_right_eq_sub] using hl

theorem Matches.centered (n : ℕ) (hc : Matches K up c m a (b+2) (h^(2^(n+2)))) (hk : Source K)
    (hh : 0 < h) (hh' : h ≤ 1) (he : tolerance h ≤ 1/16)
    (ha : a ≤ c-1) (hb : c+1 ≤ b) :
    ∃ r ∈ Icc a b, slope K r = 1/2 ∧
      1/8 ≤ (if up then deriv (slope K) r else -deriv (slope K) r) ∧
      |r-c| ≤ 4*tolerance h ∧ (∀ y ∈ Icc a b, slope K y = 1/2 → y = r) ∧
      ∀ x : ℝ, a ≤ r+x → r+x+(n+1:ℕ) ≤ b+2 →
        |iteratedDeriv n (fun y => slope K (r+y)) x - iteratedDeriv n (oriented up 0) x| ≤
          loss (n+1)*h + cap (n+2) * (4*tolerance h) := by
  have hm : Matches K up c m a (b+2) (h^4) :=
    fun y hy => (hc y hy).trans (pow_le_pow_of_le_one hh.le hh'
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ)) (by omega : 2 ≤ n+2)))
  have hj : Matches K up c m a (b+2) (h^(2^(n+1))) :=
    fun y hy => (hc y hy).trans (pow_le_pow_of_le_one hh.le hh'
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  obtain ⟨r,hr,hd,hq,hl,hu⟩ := hm.half hk hh hh' he ha hb
  exact ⟨r,hr,hd,hq,hl,hu,fun x hx hx' => (hj.recenter n hk hh hh' hx hx').trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (cap_nonneg _)))⟩

theorem Matches.width (hc : Matches K up c m a (b+2) (h^4)) (hk : Source K)
    (hh : 0 < h) (hh' : h ≤ 1) (hd : 0 < d) (hd' : d < 1/2)
    (he : tolerance h ≤ d*(1-d)/4)
    (ha : a ≤ c+offset d-1) (hb : c+offset (1-d)+1 ≤ b) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc a b,
      align up (slope K) x = d ∧ align up (slope K) y = 1-d ∧ x < y ∧
      |y-x-log ((1-d)/d)| ≤ 2*tolerance h/(d*(1-d)) ∧
      (∀ z ∈ Icc a b, align up (slope K) z = d → z = x) ∧
      (∀ z ∈ Icc a b, align up (slope K) z = 1-d → z = y) := by
  have hl : 0 < 1-d := by linarith
  have hy : d < 1-d := by linarith
  have hlog : 0 < log ((1-d)/d) := log_pos (one_lt_div hd |>.mpr hy)
  have ho : offset (1-d) = log ((1-d)/d)/2 := by simp [offset]
  have hw : offset d = -log ((1-d)/d)/2 := by
    rw [offset,← log_inv,inv_div]
  have hm : offset d ≤ offset (1-d) := by rw [ho,hw]; linarith
  obtain ⟨x,hx,h₁,_,hi,hu⟩ := hc.cross hk hh hh' hd (by linarith) he ha (by linarith)
  obtain ⟨y,hz,h₂,_,hj,hv⟩ := hc.cross hk hh hh' hl (by linarith)
    (by rw [sub_sub_cancel,mul_comm (1-d)];exact he) (by linarith) hb
  rw [sub_sub_cancel,mul_comm (1-d),ho] at hj
  rw [hw] at hi
  refine ⟨x,hx,y,hz,h₁,h₂,?_,?_,hu,hv⟩
  · by_contra! hxy
    have hL : c + offset d - 1 ≤ y := by
      have ht : tolerance h/(d*(1-d)) ≤ 1/4 := (div_le_iff₀ (mul_pos hd hl)).mpr (by linarith)
      linarith [(abs_le.mp hj).1,ho]
    obtain ⟨u,hu',hdu⟩ := intermediate_value_Icc
      (show c+offset d-1 ≤ y from hL)
      (show ContinuousOn (align up (slope K)) _ by
        have : Continuous (slope K) := continuous_iff_continuousAt.mpr
          (fun z => (hk.charted.analytic z).deriv.continuousAt)
        cases up
        · exact (continuous_const.sub this).continuousOn
        · exact this.continuousOn)
      (show d ∈ Icc (align up (slope K) (c+offset d-1)) (align up (slope K) y) from
        ⟨by linarith [(abs_le.mp (estimates hc hk hh hh' _ ⟨ha,hL.trans hz.2⟩).1).2,
          (logistic_bracket c hd (by linarith)).1,mul_pos hd hl],by linarith⟩)
    have hux := hu u ⟨ha.trans hu'.1,hu'.2.trans hz.2⟩ hdu
    have heq := le_antisymm hxy (hux ▸ hu'.2)
    rw [heq,h₁] at h₂
    linarith
  · rw [mul_div_assoc]
    exact abs_le.mpr ⟨by linarith [abs_le.mp hi,abs_le.mp hj],
      by linarith [abs_le.mp hi,abs_le.mp hj]⟩

assert_kernel_only Matches.centered
assert_kernel_only Matches.width
end TetraStereo.Engine.RingSaddle.Profile
end
