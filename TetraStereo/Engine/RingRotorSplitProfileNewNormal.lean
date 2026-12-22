import TetraStereo.Engine.RingRotorSplitProfileNew
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# A uniformly bounded analytic coordinate for the information curve

For every real s scale precision by its value there before applying the
bounded transform. This keeps the center at 1/2 even for ill-conditioned
families and infinite records.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse
open Metric

def disk (s : ℝ) := ball (s:ℂ) (1/2)

theorem disk_mem (s : ℝ) : (s:ℂ) ∈ disk s := mem_ball_self (by norm_num)

private theorem bounded_disk {s : ℝ} (F : ℕ → ℂ → ℂ)
    (hd : ∀ n, DifferentiableOn ℂ (F n) (disk s))
    (hb : ∀ n, ∀ z ∈ disk s, ‖F n z‖ ≤ 1)
    (g : ℝ → ℂ)
    (hg : ∀ x : ℝ, (x:ℂ) ∈ disk s → Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (disk s) ∧
      (∀ z ∈ disk s, ‖f z‖ ≤ 1) ∧ ∀ x : ℝ, (x:ℂ) ∈ disk s → f x = g x := by
  obtain ⟨f,hf,hf'⟩ := bounded_limit (U := disk s) isOpen_ball F hd hb
  have hfg (x : ℝ) (hx : (x:ℂ) ∈ disk s) := hf' _ hx _ (hg x hx)
  refine ⟨f,hf,?_,hfg⟩
  intro z hz
  have hh : ∀ n, F n z ∈ closedBall 0 1 :=
    fun n => by simpa [mem_closedBall] using hb n z hz
  obtain ⟨a,ha,φ,hφ,hlim⟩ := isCompact_closedBall _ _ |>.tendsto_subseq hh
  obtain ⟨q,hq,hq'⟩ := bounded_limit (U := disk s) isOpen_ball (fun n => F (φ n))
    (fun n => hd _) (fun n => hb _)
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] s) (𝓝[≠] (s:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun he => hx (Complex.ofReal_injective he)
  have hfreq : ∃ᶠ y in 𝓝[≠] (s:ℂ), f y = q y := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually (mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (disk_mem s)))] with x hx
    exact (hfg x hx).trans (hq' _ hx _ ((hg x hx).comp hφ.tendsto_atTop)).symm
  rw [hf.eqOn_of_preconnected_of_frequently_eq hq (convex_ball _ _).isPreconnected
    (disk_mem s) hfreq hz,hq' z hz a hlim]
  simpa [mem_closedBall] using ha

def variance (z : ℂ) := Complex.exp (-2*z)

theorem disk_half {z : ℂ} {s : ℝ} (hz : z ∈ disk s) : variance z ∈ Inverse.half := by
  have hv : |z.im| < 1/2 := by
    have ht := Complex.abs_im_le_norm (z-(s:ℂ))
    simpa using ht.trans_lt (show ‖z-(s:ℂ)‖ < 1/2 by simpa [disk,dist_eq_norm_sub] using hz)
  have hp : 0 < cos ((-2*z).im) := by
    norm_num [Complex.mul_im]
    exact cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hv,Real.two_le_pi],
      by linarith [abs_lt.mp hv,Real.two_le_pi]⟩
  change 0 < (Complex.exp (-2*z)).re
  rw [Complex.exp_re]
  exact mul_pos (exp_pos _) hp

def coordinate (a : ℝ) (l : List Pair) (z : ℂ) : ℂ :=
  (1 + extension l (variance z) / a)⁻¹

theorem coordinate_good {a s : ℝ} (ha : 0 < a) (l : List Pair) {z : ℂ} (hz : z ∈ disk s) :
    DifferentiableAt ℂ (coordinate a l) z ∧ ‖coordinate a l z‖ ≤ 1 := by
  obtain ⟨hr,hd⟩ := ext_good l (disk_half hz)
  have hn : 1 ≤ ‖1+extension l (variance z) / a‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.one_re,Complex.div_ofReal_re]
    exact le_add_of_nonneg_right (div_nonneg hr ha.le)
  have he := norm_pos_iff.mp (zero_lt_one.trans_le hn)
  have hv : DifferentiableAt ℂ variance z := by unfold variance; fun_prop
  unfold coordinate
  rw [norm_inv]
  exact ⟨(((hd.comp z hv).div_const _).const_add _).inv he,inv_le_one_of_one_le₀ hn⟩


/-- The class includes every finite and infinite positive clock and
also positive pointwise limits of triangular arrays. -/
structure Source (K : Curve) : Prop where
  pos : Pos K
  finite_limit : ∃ L : ℕ → List Pair, ∀ x > 0,
    Tendsto (fun n => record (L n) x) atTop (𝓝 (K x))

theorem finite_source (p : Pair) (l : List Pair) : Source (record (p::l)) :=
  ⟨record_pos _ _,fun _ => p :: l, fun _ _ => tendsto_const_nhds⟩

theorem infinite_source (S : ℕ → Pair) : Source (infoAt S 0) := by
  refine ⟨info_pos _ _,Inverse.segment S 0,?_⟩
  intro x hx
  simp only [segment_record]
  exact converges _ _ hx

variable {K : Curve}

theorem Source.chart (h : Source K) (s : ℝ) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (disk s) ∧
      (∀ z ∈ disk s, ‖f z‖ ≤ 1) ∧
      ∀ x : ℝ, (x:ℂ) ∈ disk s →
        f x = ↑((1 + K (exp (-2*x))/K (exp (-2*s)))⁻¹) := by
  obtain ⟨L,hL⟩ := h.finite_limit
  let a := K (exp (-2*s))
  have ha : 0 < a := h.pos _ (exp_pos _)
  apply bounded_disk (fun n => coordinate a (L n))
    (fun n z hz => (coordinate_good ha _ hz).1.differentiableWithinAt)
    (fun n z hz => (coordinate_good ha _ hz).2)
  intro x _
  have hv : variance x = ↑(exp (-2*x)) := by simp [variance]
  have hb := h.pos _ (exp_pos (-2*x))
  have ht := (tendsto_const_nhds (x := (1:ℝ))).add ((hL _ (exp_pos (-2*x))).div_const a)
  have hi := (Complex.continuous_ofReal.tendsto _).comp
    (ht.inv₀ (by positivity : 1+K (exp (-2*x))/a ≠ 0))
  simpa only [Function.comp_def,coordinate,hv,extension_real _ (exp_pos _),
    Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div] using hi

assert_kernel_only Source.chart
assert_kernel_only infinite_source
end TetraStereo.Engine.RingSaddle.Profile
end
