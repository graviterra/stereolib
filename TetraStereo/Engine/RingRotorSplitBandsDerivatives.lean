import TetraStereo.Engine.RingRotorSplitBandsLocal

/-! # Uniform convergence of derivatives centered at a selected actual response root -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock

variable {K : ℕ → Curve} {L r C M : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {f : ℝ → ℝ} {z l h α v a b d : ℝ} {up : Bool}

theorem Band.root_mem (H : Band K L C M up l z h)
    (hr : Tendsto (fun n => r n/L n) atTop (𝓝 z)) :
    ∀ᶠ n in atTop, r n ∈ Icc (l*L n) (h*L n) := by
  filter_upwards [hr.eventually (lt_mem_nhds H.lo),hr.eventually (gt_mem_nhds H.hi),
    H.top.eventually (eventually_gt_atTop 0)] with n hl hh hp
  exact ⟨((lt_div_iff₀ hp).mp hl).le,((div_lt_iff₀ hp).mp hh).le⟩

theorem small_tolerance {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ 1 ∧ tolerance x ≤ ε := by
  have hc : Continuous tolerance := by unfold tolerance; fun_prop
  have h₀ : tolerance 0 < ε := by simpa [tolerance] using he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
    ((hc.tendsto 0).eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds]
    with x hx ha hb
  exact ⟨hx,le_of_lt ha,hb.le⟩

theorem Band.derivatives (H : Band K L C M up l z h)
    (hr : Tendsto (fun n => r n/L n) atTop (𝓝 z))
    (hs : ∀ᶠ n in atTop, slope (K n) (r n) = 1/2) (j : ℕ) (a b : ℝ) :
    TendstoUniformlyOn (fun n => iteratedDeriv j (fun x => slope (K n) (r n+x)))
      (iteratedDeriv j (oriented up 0)) atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  let F := fun x => loss (j+1)*x + cap (j+2)*(4*tolerance x)
  have hf : Continuous F := by unfold F tolerance; fun_prop
  have h₀ : F 0 < ε := by simpa [F,tolerance] using he
  obtain ⟨x,⟨hx,hx',hx''⟩,hε⟩ := ((small_tolerance (by norm_num : (0:ℝ)<1/16)).and
    (((hf.tendsto 0).eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨h₁,h₂⟩ := Block.margins H.top H.lo H.hi hr
  filter_upwards [H.compare (x^(2^(j+2))) (by positivity),H.source,H.margins (-1) 1,hs,
    H.root_mem hr,h₁.eventually (eventually_ge_atTop (-a)),
    h₂.eventually (eventually_ge_atTop (b+((j+1:ℕ):ℝ)))] with n hm hk hm' hq hq' hl hh
  obtain ⟨w,_,_,_,_,hu,hp⟩ := hm.centered j hk hx hx' hx'' (by linarith [hm'.1]) hm'.2
  have hw := hu _ hq' hq
  subst w
  intro t ht
  rw [dist_comm,Real.dist_eq]
  exact (hp t (by linarith [ht.1]) (by linarith [ht.2])).trans_lt hε

assert_kernel_only Band.derivatives
end TetraStereo.Engine.RingSaddle.Profile.Block
