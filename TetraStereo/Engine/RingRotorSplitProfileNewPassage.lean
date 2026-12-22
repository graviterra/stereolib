import TetraStereo.Engine.RingRotorSplitProfileNewCross
import TetraStereo.Engine.RingRotorSplitProfileNewSpeed

/-!
# Root localization from the two local value models

These results apply on any comparison interval, with an extra margin of
two log units at its right end. Only log information is compared. Neither
slope estimates nor root counts are assumed.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse

def align (up : Bool) (D : Curve) (s : ℝ) := if up then D s else 1 - D s

def tolerance (h : ℝ) := (loss 1 + loss 2)*h

variable {K : Curve} {up : Bool} {c a b h d m : ℝ}

/-- A uniform bound on the half log information. The constant m permits
arbitrary normalization of the leading information. -/
def Matches (K : Curve) (up : Bool) (c m a b ε : ℝ) :=
  ∀ x ∈ Icc a b, |energy K x - (m + energy (model up c) x)| ≤ ε

theorem Matches.all_orders {x : ℝ} (n : ℕ)
    (hc : Matches K up c m a b (h^(2^(n+1)))) (hk : Source K)
    (hh : 0 < h) (hh' : h ≤ 1) (ha : a ≤ x) (hb : x + (n+1:ℕ) ≤ b) :
    |iteratedDeriv n (slope K) x - iteratedDeriv n (oriented up c) x| ≤ loss (n+1) * h := by
  rw [← model_slope]
  exact stability hk.charted (model_charted up c) hh hh' n
    (fun y hy => hc y ⟨ha.trans hy.1,hy.2.trans hb⟩)

theorem align_diff {D : Curve} {x : ℝ} (hd : DifferentiableAt ℝ D x) (u : Bool) :
    deriv (align u D) x = if u then deriv D x else -deriv D x := by
  cases u
  · simp only [Bool.false_eq_true,if_false]
    exact (hd.hasDerivAt.const_sub _).deriv
  · rfl

theorem estimates (hc : Matches K up c m a (b+2) (h^4)) (hk : Source K)
    (hh : 0 < h) (hh' : h ≤ 1) (x : ℝ) (hx : x ∈ Icc a b) :
    |align up (slope K) x - logistic c x| ≤ tolerance h ∧
    |deriv (align up (slope K)) x - deriv (logistic c) x| ≤ tolerance h := by
  have hs : Matches K up c m a (b+2) (h^(2^(0+1))) :=
    fun y hy => (hc y hy).trans (pow_le_pow_of_le_one hh.le hh' (by norm_num))
  have ht := hs.all_orders 0 hk hh hh' hx.1 (by push_cast; linarith [hx.2])
  have hi := hc.all_orders 1 hk hh hh' hx.1 (by push_cast; linarith [hx.2])
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at ht hi
  have hm := mul_pos (loss_pos 1) hh
  have hn := mul_pos (loss_pos 2) hh
  have ht' := ht.trans (show loss (0+1)*h ≤ tolerance h by
    unfold tolerance; linarith)
  have hi' := hi.trans (show loss (1+1)*h ≤ tolerance h by
    unfold tolerance; linarith)
  rw [align_diff (D := slope K) (hk.charted.analytic x).deriv.differentiableAt]
  cases up
  · simp only [align,oriented,Bool.false_eq_true,if_false] at ht' hi' ⊢
    have hl := ((logistic_diff c x).differentiableAt.hasDerivAt.const_sub 1).deriv
    change |deriv (slope K) x - deriv (fun t => 1-logistic c t) x| ≤ tolerance h at hi'
    rw [hl] at hi'
    exact ⟨abs_le.mpr (by constructor <;> linarith [abs_le.mp ht']),
      abs_le.mpr (by constructor <;> linarith [abs_le.mp hi'])⟩
  · exact ⟨ht',hi'⟩

theorem Matches.cross (hc : Matches K up c m a (b+2) (h^4)) (hk : Source K)
    (hh : 0 < h) (hh' : h ≤ 1) (hd : 0 < d) (hd' : d < 1)
    (he : tolerance h ≤ d*(1-d)/4)
    (ha : a ≤ c+offset d-1) (hb : c+offset d+1 ≤ b) :
    ∃ x ∈ Icc a b, align up (slope K) x = d ∧
      d*(1-d)/2 ≤ deriv (align up (slope K)) x ∧
      |x - (c + offset d)| ≤ tolerance h/(d*(1-d)) ∧
      ∀ y ∈ Icc a b, align up (slope K) y = d → y = x := by
  have hdK : Continuous (slope K) := continuous_iff_continuousAt.mpr
    (fun x => (hk.charted.analytic x).deriv.continuousAt)
  have hl : Continuous (align up (slope K)) := by
    cases up
    · exact continuous_const.sub hdK
    · exact hdK
  exact unique_crossing hd hd' he ha hb hl
    (fun x hx => (estimates hc hk hh hh' x hx).1)
    (fun x hx => (estimates hc hk hh hh' x hx).2)

theorem Matches.half (hc : Matches K up c m a (b+2) (h^4)) (hk : Source K)
    (hh : 0 < h) (hh' : h ≤ 1) (he : tolerance h ≤ 1/16)
    (ha : a ≤ c-1) (hb : c+1 ≤ b) :
    ∃ x ∈ Icc a b, slope K x = 1/2 ∧
      1/8 ≤ (if up then deriv (slope K) x else -deriv (slope K) x) ∧
      |x - c| ≤ 4*tolerance h ∧
      ∀ y ∈ Icc a b, slope K y = 1/2 → y = x := by
  have ho : offset (1/2) = 0 := by norm_num [offset]
  obtain ⟨x,hx,hd,hp,hl,hu⟩ := hc.cross hk hh hh'
    (show (0:ℝ)<1/2 by norm_num) (by norm_num) (by linarith)
    (by simpa only [ho,add_zero]) (by simpa only [ho,add_zero])
  rw [align_diff (D := slope K) (hk.charted.analytic x).deriv.differentiableAt] at hp
  rw [ho,add_zero,le_div_iff₀ (by norm_num : (0:ℝ)<1/2*(1-1/2))] at hl
  refine ⟨x,hx,?_,by linarith,by linarith,?_⟩
  · cases up <;> simp only [align,Bool.false_eq_true,if_false,if_true] at hd <;> linarith
  · intro y hy hy'
    apply hu _ hy
    cases up <;> simp only [align,Bool.false_eq_true,if_false,if_true] <;> linarith

assert_kernel_only Matches.all_orders
assert_kernel_only Matches.cross
assert_kernel_only Matches.half
end TetraStereo.Engine.RingSaddle.Profile
end
