import TetraStereo.Engine.RingRotorSplitDepthNewBoth

/-! # Opposite extrema, in mean and L¹, without weak convergence assumptions -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ] {β : ℝ}

theorem Online.later_mean (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    Tendsto (mean μ v (later X a β)) atTop (𝓝 (1/2)) := by
  obtain ⟨hd,hg⟩ := discount_mem ha ha' hb hb' K
  obtain ⟨_,_,he⟩ := H.both_upper ha ha' hb hb'
  obtain ⟨_,_,he'⟩ := H.cert_upper ha ha' hd (hg.trans hb')
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (H.cert_mean ha ha' hd (hg.trans hb')) (H.both_mean ha ha' hb hb')
  · filter_upwards [he',H.later_int ha ha' hb hb',eventually_gt_atTop 0] with L hm hj hL
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (integral_mono_ae hm.1 hj ?_)
      H.nondegenerate.le) (sq_nonneg L)
    filter_upwards [H.toClock.ae_bound] with ω hw using Nat.cast_le.mpr
      (pair_lower X ha ha' hb hb' hL ω hw)
  · filter_upwards [he,H.later_int ha ha' hb hb'] with L hm hj
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (integral_mono hj hm.1 ?_)
      H.nondegenerate.le) (sq_nonneg L)
    exact fun ω => Nat.cast_le.mpr (max_le_max (retro_le X L ha ha' hb' ω)
      (retro_le (-X) L ha ha' hb' ω))

def discrepancy (μ : Measure Ω) (X : ℕ → Ω → ℝ) (a β v L : ℝ) :=
  v * (∫ ω, |(firstCert X a β L ω : ℝ) - (later X a β L ω : ℝ)| ∂μ) / L^2

theorem Online.opposite (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    Tendsto (discrepancy μ X a β v) atTop (𝓝 0) := by
  obtain ⟨_,_,he⟩ := H.both_upper ha ha' hb hb'
  obtain ⟨_,_,he'⟩ := H.cert_upper ha ha' hb hb'
  have h := (((H.both_mean ha ha' hb hb').const_mul 2).sub
    (H.cert_mean ha ha' hb hb')).sub (H.later_mean ha ha' hb hb')
  rw [show (2:ℝ)*(1/2)-1/2-1/2 = 0 by norm_num] at h
  apply squeeze_zero' _ _ h
  · apply Eventually.of_forall
    intro L
    exact div_nonneg (mul_nonneg H.nondegenerate.le (integral_nonneg (fun _ => abs_nonneg _)))
      (sq_nonneg _)
  filter_upwards [he,he',H.later_int ha ha' hb hb'] with L hg ht hm
  let T := fun ω => (firstCert X a β L ω : ℝ)
  let M := fun ω => (later X a β L ω : ℝ)
  let U := fun ω => (both X a β L ω : ℝ)
  have ht' : Integrable T μ := ht.1
  have hm' : Integrable M μ := hm
  have hu' : Integrable U μ := hg.1
  have hi : Integrable (fun ω => 2*U ω - T ω) μ := (hu'.const_mul _).sub ht'
  have h₁ : (∫ ω, |T ω - M ω| ∂μ) ≤ ∫ ω, 2*U ω - T ω - M ω ∂μ := by
    apply integral_mono (show Integrable (fun ω => |T ω-M ω|) μ from (ht'.sub hm').abs)
      (show Integrable (fun ω => 2*U ω-T ω-M ω) μ from hi.sub hm')
    intro ω
    have hT : T ω ≤ U ω := Nat.cast_le.mpr (le_max_left _ _)
    have hM : M ω ≤ U ω := Nat.cast_le.mpr (max_le_max (retro_le X L ha ha' hb' ω)
      (retro_le (-X) L ha ha' hb' ω))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [integral_sub hi hm',integral_sub (hu'.const_mul _) ht',integral_const_mul] at h₁
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ H.nondegenerate.le) (sq_nonneg L)) ?_
  simp only [mean,T,M,U]
  exact le_of_eq (by ring)

assert_kernel_only Online.later_mean
assert_kernel_only Online.opposite
end TetraStereo.Engine.RingSaddle.Depth
