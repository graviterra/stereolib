import TetraStereo.Engine.RingRotorSplitProfileNewNormal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# A uniform derivative bound of every positive order

A disk independent of the clock, tilt, and horizon suffices. On this disk
the rescaled precision stays within the domain of two bounded logarithms.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse
open Metric

private def displacement (f : ℂ → ℂ) (z : ℂ) := 2 * f z - 1
private def difference (f : ℂ → ℂ) (z : ℂ) :=
  (Complex.log (1 + -displacement f z) - Complex.log (1 + displacement f z)) / 2

variable {s : ℝ} {f : ℂ → ℂ}

private theorem deviation (hf : AnalyticOnNhd ℂ f (disk s))
    (hb : ∀ z ∈ disk s, ‖f z‖ ≤ 1) (he : f s = 1/2)
    {z : ℂ} (hz : z ∈ ball (s:ℂ) (1/16)) : ‖displacement f z‖ ≤ 1/2 := by
  have hs : ball (s:ℂ) (1/16) ⊆ disk s := ball_subset_ball (by norm_num)
  have hu := hf.differentiableOn
  have hd : ‖f z - f s‖ ≤ 4 * ‖z-(s:ℂ)‖ := by
    apply (convex_ball (s:ℂ) (1/16)).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w (hs hw)).differentiableAt) _ (mem_ball_self (by norm_num)) hz
    intro w hw
    have hh : closedBall w (1/4) ⊆ disk s := by
      intro y hy
      rw [mem_closedBall] at hy
      rw [mem_ball] at hw
      apply mem_ball.mpr
      linarith [dist_triangle y w (s:ℂ)]
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
      (hu.diffContOnCl_ball hh) (fun y hy => hb _ (hh (sphere_subset_closedBall hy)))).trans
        (by norm_num)
  have hq := mem_ball.mp hz
  rw [dist_eq_norm_sub] at hq
  rw [show displacement f z = 2*(f z - f s) by unfold displacement; rw [he]; ring,
    norm_mul,Complex.norm_two]
  linarith

private theorem local_difference (hf : AnalyticOnNhd ℂ f (disk s))
    (hb : ∀ z ∈ disk s, ‖f z‖ ≤ 1) (he : f s = 1/2)
    {z : ℂ} (hz : z ∈ ball (s:ℂ) (1/16)) :
    AnalyticAt ℂ (difference f) z ∧ ‖difference f z‖ ≤ 1 := by
  have hd := deviation hf hb he hz
  have hd' : ‖-displacement f z‖ ≤ 1/2 := by rw [norm_neg]; exact hd
  have hu : AnalyticAt ℂ (displacement f) z :=
    (analyticAt_const.mul (hf _ (ball_subset_ball (by norm_num : (1:ℝ)/16 ≤ 1/2) hz))).sub
      analyticAt_const
  constructor
  · exact (((analyticAt_const.add hu.neg).clog
      (Complex.mem_slitPlane_of_norm_lt_one (hd'.trans_lt one_half_lt_one))).sub
        ((analyticAt_const.add hu).clog
          (Complex.mem_slitPlane_of_norm_lt_one (hd.trans_lt one_half_lt_one)))).div
            analyticAt_const (by norm_num)
  · rw [difference,norm_div,Complex.norm_two,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (norm_sub_le _ _).trans
    linarith [Complex.norm_log_one_add_half_le_self hd',
      Complex.norm_log_one_add_half_le_self hd]

private theorem difference_real {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : f x = ↑((1+b/a)⁻¹)) :
    (difference f x).re = -(log a / 2) + log b / 2 := by
  have hu : 1 + -displacement f x = ↑(2*b/(a+b)) := by
    unfold displacement
    rw [he]
    push_cast
    have h : (a:ℂ) + b ≠ 0 := by exact_mod_cast (_root_.add_pos ha hb).ne'
    have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [show 1 + (b:ℂ) / a = (a+b)/a by field_simp]
    field_simp
    ring
  have hv : 1 + displacement f x = ↑(2*a/(a+b)) := by
    unfold displacement
    rw [he]
    push_cast
    have h : (a:ℂ) + b ≠ 0 := by exact_mod_cast (_root_.add_pos ha hb).ne'
    have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [show 1 + (b:ℂ) / a = (a+b)/a by field_simp]
    field_simp
    ring
  rw [difference,hu,hv,← Complex.ofReal_log (by positivity),← Complex.ofReal_log (by positivity)]
  norm_cast
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) hb.ne',log_mul (by positivity) ha.ne']
  ring

private theorem real_transfer (hf : AnalyticAt ℂ f s) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => (f x).re) s = (iteratedDeriv n f s).re := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ', ← ih hf.deriv]
    refine EventuallyEq.iteratedDeriv_eq _ ?_
    filter_upwards [(Complex.continuous_ofReal.tendsto s).eventually
      hf.eventually_analyticAt] with x hx
    exact hx.differentiableAt.hasDerivAt.real_of_complex.deriv

/-- A clock-independent radius gives an explicit common bound of each order. -/
def cap (n : ℕ) : ℝ := n.factorial * 1 / ((1:ℝ)/32)^n

theorem cap_nonneg (n : ℕ) : 0 ≤ cap n := by unfold cap; positivity

structure Charted (K : Curve) : Prop where
  pos : Pos K
  local_chart : ∀ s : ℝ, ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (disk s) ∧
    (∀ z ∈ disk s, ‖f z‖ ≤ 1) ∧
    ∀ x : ℝ, (x:ℂ) ∈ disk s → f x = ↑((1 + K (exp (-2*x))/K (exp (-2*s)))⁻¹)

variable {K : Curve}

theorem Source.charted (h : Source K) : Charted K := ⟨h.pos,h.chart⟩

theorem Charted.local_energy (h : Charted K) (s : ℝ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (s:ℂ) (1/16)) ∧
      (∀ z ∈ ball (s:ℂ) (1/16), ‖g z‖ ≤ 1) ∧
      (fun x : ℝ => (g x).re) =ᶠ[𝓝 s] fun x => -(energy K s) + energy K x := by
  obtain ⟨f,hf,hb,he⟩ := h.local_chart s
  have ht : f s = 1/2 := by
    rw [he _ (disk_mem s),div_self (h.pos _ (exp_pos _)).ne']
    norm_num
  refine ⟨difference f,fun _ hz => (local_difference hf hb ht hz).1,
    fun _ hz => (local_difference hf hb ht hz).2,?_⟩
  filter_upwards [(Complex.continuous_ofReal.tendsto s).eventually
    (isOpen_ball.mem_nhds (disk_mem s))] with x hx
  exact difference_real (h.pos _ (exp_pos _)) (h.pos _ (exp_pos _)) (he _ hx)

theorem Charted.analytic (h : Charted K) (s : ℝ) : AnalyticAt ℝ (energy K) s := by
  obtain ⟨g,hg,_,he⟩ := h.local_energy s
  apply (analyticAt_const (v := energy K s) |>.add
    (hg _ (mem_ball_self (by norm_num))).re_ofReal).congr
  filter_upwards [he] with x hx
  change (g x).re = -(energy K s) + energy K x at hx
  change energy K s + (g x).re = energy K x
  rw [hx]
  ring

theorem Charted.bound (h : Charted K) (s : ℝ) {n : ℕ} (hn : 0 < n) :
    |iteratedDeriv n (energy K) s| ≤ cap n := by
  obtain ⟨g,hg,hb,he⟩ := h.local_energy s
  have hs : closedBall (s:ℂ) (1/32) ⊆ ball (s:ℂ) (1/16) :=
    closedBall_subset_ball (by norm_num)
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1/32) (hg.differentiableOn.diffContOnCl_ball hs)
    (fun z hz => hb z (hs (sphere_subset_closedBall hz)))
  have ht := he.iteratedDeriv_eq n
  rw [iteratedDeriv_const_add hn,real_transfer (hg _ (mem_ball_self (by norm_num)))] at ht
  rw [← ht]
  exact (Complex.abs_re_le_norm _).trans hC

theorem Source.all_orders (h : Source K) (s : ℝ) (n : ℕ) :
    |iteratedDeriv n (slope K) s| ≤ cap (n+1) := by
  rw [slope,← iteratedDeriv_succ']
  exact h.charted.bound s (Nat.succ_pos _)

assert_kernel_only Charted.bound
assert_kernel_only Source.all_orders
end TetraStereo.Engine.RingSaddle.Profile
end
