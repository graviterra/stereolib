import TetraStereo.Engine.RingRotorSplitExtremaLast
import TetraStereo.Engine.RingRotorSplitConcaveLimit
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A quantitative L¹ stability theorem for the molecular response

On an interval containing no interior turn, the slope of a record high
is either zero or one. Every approximating slope in [0,1] therefore errs
in a single direction on that interval. Only height errors at the endpoints
and at the finitely many turns can contribute to the integrated error.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace TetraStereo.Engine.RingSaddle.Response
open Extrema Bridge.Scale
variable {f H D : ℝ → ℝ} {a b ε : ℝ}

/-- Slopes need no uniform modulus of continuity. -/
structure UnitSlope (H D : ℝ → ℝ) : Prop where
  diff : ∀ x, HasDerivAt H (D x) x
  bounds : ∀ x, D x ∈ Icc (0:ℝ) 1

theorem UnitSlope.integrable (h : UnitSlope H D) (a b : ℝ) :
    IntervalIntegrable D volume a b := by
  have hm : Measurable D := by
    rw [show D = deriv H from funext fun x => (h.diff x).deriv.symm]
    exact measurable_deriv H
  apply IntegrableOn.intervalIntegrable
  unfold Set.uIcc
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h.bounds x).1]
    exact (h.bounds x).2)

theorem mark_int (hf : Extrema.Path f) (a b : ℝ) :
    IntervalIntegrable (mark f) volume a b := by
  apply IntegrableOn.intervalIntegrable
  unfold Set.uIcc
  exact Integrable.of_bound hf.mark_measurable.aestronglyMeasurable 1
    (Eventually.of_forall (Extrema.Path.mark_bound f))

/-- A turn at the left endpoint is harmless under the incoming convention. -/
theorem error_cell (hf : Extrema.Path f) (hd : UnitSlope H D)
    (ha : 0 < a) (hab : a ≤ b) (ht : ∀ x ∈ Ioo a b, ¬Switch f x) :
    (∫ x in a..b, |D x - mark f x|) =
      |(H b - high f b) - (H a - high f a)| := by
  have hm (x) (hx : x ∈ Ioc a b) : mark f x = mark f b := by
    refine (hf.unchanged (ha.trans hx.1) hx.2 ?_).symm
    exact eq_empty_of_forall_notMem fun y hy =>
      ht y ⟨hx.1.trans_le hy.1.1,hy.1.2⟩ hy.2
  have hi : (∫ x in a..b, D x - mark f x) = (H b - high f b) - (H a - high f a) := by
    rw [intervalIntegral.integral_sub (hd.integrable a b) (mark_int hf a b),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd.diff x) (hd.integrable a b),
      hf.integral ha hab]
    ring
  have hn := intervalIntegral.integral_nonneg (μ := volume) (f := fun x => |D x - mark f x|) hab
    (fun x _ => abs_nonneg _)
  rw [← hi]
  rcases mark_cases f b with h|h
  · have he : (∫ x in a..b, |D x - mark f x|) = ∫ x in a..b, D x - mark f x := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le hab]
      exact Eventually.of_forall fun x hx => abs_of_nonneg (by
        rw [hm x hx,h,sub_zero]; exact (hd.bounds x).1)
    rw [he] at hn ⊢
    exact (abs_of_nonneg hn).symm
  · have he : (∫ x in a..b, |D x - mark f x|) = ∫ x in a..b, -(D x - mark f x) := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le hab]
      exact Eventually.of_forall fun x hx => abs_of_nonpos (by
        rw [hm x hx,h]; exact sub_nonpos.mpr (hd.bounds x).2)
    rw [intervalIntegral.integral_neg] at he
    rw [he] at hn ⊢
    exact (abs_of_nonpos (neg_nonneg.mp hn)).symm

theorem error_partition (hf : Extrema.Path f) (hd : UnitSlope H D)
    (ha : 0 < a) (hab : a ≤ b) (s : Finset ℝ)
    (hs : ∀ x, x ∈ s ↔ x ∈ Ioo a b ∧ Switch f x)
    (he : ∀ x ∈ Icc a b, |H x - high f x| ≤ ε) :
    (∫ x in a..b, |D x - mark f x|) ≤ 2 * (s.card + 1 : ℝ) * ε := by
  classical
  have cell {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b)
      (hn : ∀ x ∈ Ioo u v, ¬Switch f x) :
      (∫ x in u..v, |D x - mark f x|) ≤ 2 * ε := by
    rw [error_cell hf hd (ha.trans_le hu) huv hn]
    refine (abs_sub _ _).trans ?_
    linarith [he u ⟨hu,huv.trans hv⟩,he v ⟨hu.trans huv,hv⟩]
  induction s using Finset.induction_on_max generalizing b with
  | h0 =>
    simpa using cell le_rfl hab le_rfl (fun x hx h => by
      simpa using (hs x).mpr ⟨hx,h⟩)
  | step z s hz ih =>
    obtain ⟨⟨haz,hzb⟩,_⟩ := (hs z).mp (Finset.mem_insert_self _ _)
    have hn : z ∉ s := fun h => (hz z h).false
    have hs' (x : ℝ) : x ∈ s ↔ x ∈ Ioo a z ∧ Switch f x := by
      constructor
      · intro hx
        obtain ⟨h1,h2⟩ := (hs x).mp (Finset.mem_insert_of_mem hx)
        exact ⟨⟨h1.1,hz x hx⟩,h2⟩
      · rintro ⟨hx,h2⟩
        exact (Finset.mem_insert.mp ((hs x).mpr ⟨⟨hx.1,hx.2.trans hzb⟩,h2⟩)).resolve_left hx.2.ne
    have hr := cell haz.le hzb.le le_rfl (fun x hx h => by
      have hh := (hs x).mpr ⟨⟨haz.trans hx.1,hx.2⟩,h⟩
      exact (hz x ((Finset.mem_insert.mp hh).resolve_left hx.1.ne')).not_ge hx.1.le)
    have hl := ih haz.le hs' (fun x hx => he x ⟨hx.1,hx.2.trans hzb.le⟩)
    have hl' := hl (fun h₁ h₂ h₃ => cell h₁ h₂ (h₃.trans hzb.le))
    have hi (u v) := ((hd.integrable u v).sub (mark_int hf u v)).abs
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi a z) (hi z b),
      Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    linarith

assert_kernel_only error_cell
assert_kernel_only error_partition

theorem error_bound (hf : Extrema.Path f) (hd : UnitSlope H D)
    (ha : 0 < a) (hab : a ≤ b) (he : ∀ x ∈ Icc a b, |H x - high f x| ≤ ε) :
    (∫ x in a..b, |D x - mark f x|) ≤ 2 * ((turns f a b).ncard + 1 : ℝ) * ε := by
  classical
  let s := {x | x ∈ Ioo a b ∧ Switch f x}
  have hs : s ⊆ turns f a b := fun x hx => ⟨⟨hx.1.1.le,hx.1.2⟩,hx.2⟩
  have hfin := hf.turns_finite ha hab
  have ht := hfin.subset hs
  have hh := error_partition hf hd ha hab ht.toFinset (fun _ => ht.mem_toFinset) he
  rw [← Set.ncard_eq_toFinset_card _ ht] at hh
  have hle : (s.ncard : ℝ) ≤ (turns f a b).ncard := by exact_mod_cast Set.ncard_le_ncard hs hfin
  have hε := (abs_nonneg _).trans (he a ⟨le_rfl,hab⟩)
  exact hh.trans (by gcongr)

/-- The scale variable is the multiplier of minus log displacement amplitude. -/
def height (J : ℝ → ℝ) (L c : ℝ) := Real.log (J (Real.exp (2*(c*L)))) / 2 / L

def sensitivity (J : ℝ → ℝ) (L c : ℝ) := response J (Real.exp (2*(c*L)))

theorem unitSlope_height {J : ℝ → ℝ} {L : ℝ} (hJ : Shape J)
    (hj : ∀ t > 0, 0 < J t) (hL : 0 < L) :
    UnitSlope (height J L) (sensitivity J L) := by
  refine ⟨fun c => ?_,fun _ => hJ.bounds (Real.exp_pos _)⟩
  have h := ((hJ.log_deriv (c*L) (hj _ (Real.exp_pos _))).comp c
    ((hasDerivAt_id' c).mul_const L)).div_const L
  simpa only [one_mul, mul_div_cancel_right₀ _ hL.ne', height, sensitivity,
    Function.comp_def] using h

/-- Uniform convergence and strong L¹ convergence from pointwise heights alone. -/
theorem strong_transfer (hf : Extrema.Path f) {G V : ℕ → ℝ → ℝ}
    (hg : ∀ n, UnitSlope (G n) (V n)) (ha : 0 < a) (hab : a ≤ b)
    (hp : ∀ x ∈ Icc a b, Tendsto (fun n => G n x) atTop (𝓝 (high f x))) :
    TendstoUniformlyOn G (high f) atTop (Icc a b) ∧
    Tendsto (fun n => ∫ x in a..b, |V n x - mark f x|) atTop (𝓝 0) := by
  have hl (n) : LipschitzWith 1 (G n) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => ((hg n).diff x).differentiableAt)
    intro x
    rw [((hg n).diff x).deriv]
    exact_mod_cast (show ‖V n x‖ ≤ (1:ℝ) by
      rw [Real.norm_eq_abs,abs_of_nonneg ((hg n).bounds x).1]
      exact ((hg n).bounds x).2)
  have hu : TendstoUniformlyOn G (high f) atTop (Icc a b) := by
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    have h3 : 0 < ε/3 := by positivity
    refine ⟨Metric.ball x (ε/3) ∩ Icc a b, inter_mem (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x h3)) self_mem_nhdsWithin, ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp (hp x hx) _ h3)] with n hn
    rintro y ⟨hy,hy'⟩
    replace hy := Metric.mem_ball.mp hy
    have hf' := hf.high_lip (ha.le.trans hy'.1) (ha.le.trans hx.1)
    rw [← Real.dist_eq, ← Real.dist_eq] at hf'
    have hd := (hl n).dist_le_mul y x
    simp only [NNReal.coe_one,one_mul] at hd
    linarith [dist_triangle (high f y) (high f x) (G n y),
      dist_triangle (high f x) (G n x) (G n y), dist_comm (G n x) (high f x),
      dist_comm (G n x) (G n y)]
  refine ⟨hu,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let C := 2 * ((turns f a b).ncard + 1 : ℝ)
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε / (2*C)) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (intervalIntegral.integral_nonneg hab
    (fun x _ => abs_nonneg _))]
  refine lt_of_le_of_lt (error_bound hf (hg n) ha hab (ε := ε / (2*C)) ?_) ?_
  · intro x hx
    rw [← Real.dist_eq,dist_comm]
    exact (hn x hx).le
  · change C * (ε/(2*C)) < ε
    field_simp
    linarith

assert_kernel_only error_bound
assert_kernel_only strong_transfer
assert_kernel_only unitSlope_height
end TetraStereo.Engine.RingSaddle.Response
