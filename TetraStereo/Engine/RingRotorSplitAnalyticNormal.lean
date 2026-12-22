import TetraStereo.Engine.RingRotorSplitInverseLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Bounded holomorphic limits for the split clock

Pointwise convergence on the positive axis suffices. On a complex domain
use a common ultrafilter and promote pointwise to local uniform convergence
by the Cauchy derivative bound on smaller balls.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Filter Set Metric
open scoped Topology

theorem bounded_limit {U : Set ℂ} (ho : IsOpen U)
    (F : ℕ → ℂ → ℂ) (hd : ∀ n, DifferentiableOn ℂ (F n) U)
    (hb : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ 1) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧
      ∀ z ∈ U, ∀ l : ℂ, Tendsto (fun n => F n z) atTop (𝓝 l) → f z = l := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hex (z : ℂ) : ∃ a : ℂ, z ∈ U → Tendsto (fun n => F n z) u (𝓝 a) := by
    by_cases hz : z ∈ U
    · obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
        (u.map (fun n => F n z)) (by
          apply le_principal_iff.mpr
          change {n | F n z ∈ closedBall 0 1} ∈ (u : Filter ℕ)
          exact Eventually.of_forall fun n => by simpa [mem_closedBall] using hb n z hz)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose f hf using hex
  refine ⟨f,?_,fun z hz _ hl => tendsto_nhds_unique (hf z hz)
    (hl.mono_left (Ultrafilter.of_le _))⟩
  have ht : TendstoLocallyUniformlyOn F f (u : Filter ℕ) U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp ho z hz
    have hr' : 0 < r/2 := by positivity
    have hball {w : ℂ} (hw : w ∈ ball z (r/2)) : closedBall w (r/2) ⊆ U := by
      intro y hy
      apply hrU
      rw [mem_ball] at hw ⊢
      rw [mem_closedBall] at hy
      linarith [dist_triangle y w z]
    have hs : ball z (r/2) ⊆ U := (ball_subset_ball (by linarith : r/2 ≤ r)).trans hrU
    have he (n : ℕ) {w : ℂ} (hw : w ∈ ball z (r/2)) :
        dist (F n w) (F n z) ≤ (1/(r/2))*dist w z := by
      rw [dist_eq_norm_sub,dist_eq_norm_sub]
      apply (convex_ball z (r/2)).norm_image_sub_le_of_norm_deriv_le
        (fun y hy => (hd n).differentiableAt (ho.mem_nhds (hs hy))) _ (mem_ball_self hr') hw
      intro y hy
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr'
        ((hd n).diffContOnCl_ball (hball hy))
        (fun a ha => hb n a (hball hy (sphere_subset_closedBall ha)))
    let d := min (r/2) (ε/3 * (r/2))
    have hd' : 0 < d := by unfold d; positivity
    refine ⟨ball z d,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hd'),?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp (hf z hz)) (ε/3) (by positivity)] with n hn
    intro w hw
    obtain ⟨hw₁,hw₂⟩ := lt_min_iff.mp (mem_ball.mp hw)
    have hw' : w ∈ ball z (r/2) := hw₁
    have hlim := le_of_tendsto ((hf w (hs hw')).dist (hf z hz))
      (Eventually.of_forall (fun i => he i hw'))
    have hk : (1/(r/2))*dist w z < ε/3 := by
      rw [one_div,inv_mul_lt_iff₀ hr',mul_comm]
      exact hw₂
    linarith only [dist_triangle (f w) (f z) (F n w), dist_triangle (f z) (F n z) (F n w),
      dist_comm (F n z) (f z),dist_comm (F n z) (F n w),hlim,hk,he n hw',hn]
  exact (ht.differentiableOn (Eventually.of_forall hd) ho).analyticOnNhd ho

assert_kernel_only bounded_limit

end TetraStereo.Engine.RingSaddle.Inverse
end
