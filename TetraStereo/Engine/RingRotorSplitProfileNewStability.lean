import TetraStereo.Engine.RingRotorSplitProfileNewJet
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quantitative derivative stability from local value estimates

An energy error of order h^(2^n) on a one-sided interval controls the
nth derivative with error O(h). No derivative convergence is an input.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse

theorem analytic_iterate {F : Curve} {s : ℝ} (h : AnalyticAt ℝ F s) (n : ℕ) :
    AnalyticAt ℝ (iteratedDeriv n F) s := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem one_step {F : Curve} (hf : ∀ x, AnalyticAt ℝ F x) {E M h x : ℝ}
    (hh : 0 < h) (hm : 0 ≤ M)
    (hM : ∀ y, |deriv (deriv F) y| ≤ M)
    (hx : |F x| ≤ E * h^2) (hy : |F (x+h)| ≤ E * h^2) :
    |deriv F x| ≤ (2*E+M)*h := by
  have hd : Differentiable ℝ F := fun y => (hf y).differentiableAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope F (lt_add_of_pos_right x hh)
    hd.continuous.continuousOn hd.differentiableOn
  have hs : |deriv F z| ≤ 2*E*h := by
    rw [he,add_sub_cancel_left,abs_div,abs_of_pos hh,div_le_iff₀ hh]
    linarith only [abs_sub (F (x+h)) (F x),hx,hy]
  have hb := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := deriv F) (fun y _ => (hf y).deriv.differentiableAt)
    (fun y _ => show ‖deriv (deriv F) y‖ ≤ M by simpa using hM y)
    (mem_univ x) (mem_univ z)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hz.1)] at hb
  have hu := hb.trans (mul_le_mul_of_nonneg_left (by linarith [hz.2] : z-x ≤ h) hm)
  have ha := abs_le.mp hu
  have hz' := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def loss : ℕ → ℝ
  | 0 => 1
  | n+1 => 2*loss n + 2*cap (n+2)

theorem loss_pos (n : ℕ) : 0 < loss n := by
  induction n with
  | zero => simp [loss]
  | succ n ih => rw [loss]; linarith [cap_nonneg (n+2)]

private theorem iterate_bound {F : Curve} (hf : ∀ x, AnalyticAt ℝ F x)
    (hm : ∀ n : ℕ, 0 < n → ∀ y, |iteratedDeriv n F y| ≤ 2*cap n)
    {h x : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (n : ℕ) (he : ∀ y ∈ Icc x (x+n), |F y| ≤ h^(2^n)) :
    |iteratedDeriv n F x| ≤ loss n * h := by
  induction n generalizing h x with
  | zero => simpa [loss] using he x (by simp)
  | succ n ih =>
    rw [iteratedDeriv_succ,loss]
    have hq : h^2 ≤ 1 := pow_le_one₀ hh.le hh'
    refine one_step (fun y => analytic_iterate (hf y) _) hh
      (mul_nonneg (by norm_num) (cap_nonneg _)) ?_ ?_ ?_
    · intro y
      rw [← iteratedDeriv_succ,← iteratedDeriv_succ]
      exact hm _ (by omega) _
    · apply ih (by positivity) hq
      intro y hy
      rw [← pow_mul,← pow_succ']
      apply he
      exact ⟨hy.1,by push_cast; linarith [hy.2]⟩
    · apply ih (by positivity) hq
      intro y hy
      rw [← pow_mul,← pow_succ']
      apply he
      exact ⟨by linarith [hy.1],by push_cast; linarith [hy.2]⟩

variable {K H : Curve} {h x c : ℝ}

theorem stability (hK : Charted K) (hH : Charted H) (hh : 0 < h) (hh' : h ≤ 1)
    (n : ℕ) (he : ∀ y ∈ Icc x (x+(n+1:ℕ)),
      |energy K y - (c + energy H y)| ≤ h^(2^(n+1))) :
    |iteratedDeriv n (slope K) x - iteratedDeriv n (slope H) x| ≤ loss (n+1) * h := by
  let F := fun y => energy K y - (c + energy H y)
  have hf (y : ℝ) : AnalyticAt ℝ F y :=
    (hK.analytic y).sub (analyticAt_const.add (hH.analytic y))
  have hid (m : ℕ) (hm : 0 < m) (y : ℝ) :
      iteratedDeriv m F y = iteratedDeriv m (energy K) y - iteratedDeriv m (energy H) y := by
    have hs : AnalyticAt ℝ (fun v => c + energy H v) y :=
      analyticAt_const.add (hH.analytic y)
    unfold F
    rw [iteratedDeriv_fun_sub (hK.analytic y).contDiffAt hs.contDiffAt,
      iteratedDeriv_const_add hm]
  have hb (m : ℕ) (hm : 0 < m) (y : ℝ) : |iteratedDeriv m F y| ≤ 2 * cap m := by
    rw [hid m hm]
    exact (abs_sub _ _).trans (by linarith [hK.bound y hm,hH.bound y hm])
  have ht := iterate_bound hf hb hh hh' (n+1) he
  rw [hid _ (Nat.succ_pos n),iteratedDeriv_succ',iteratedDeriv_succ'] at ht
  exact ht

assert_kernel_only stability
end TetraStereo.Engine.RingSaddle.Profile
end
