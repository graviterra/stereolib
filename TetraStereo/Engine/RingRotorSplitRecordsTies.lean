import TetraStereo.Engine.RingRotorSplitBiasNewFuture
import TetraStereo.Engine.RingRotorSplitRetroDiffuse

/-! # A past level cannot predict a future path functional across a positive time gap -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t u : ℝ} [IsProbabilityMeasure μ]

theorem Process.after_pair (P : Process μ ℱ B) (ht : 0 ≤ t) {Y : Ω → ℝ}
    (hY : Measurable[ℱ t] Y) :
    μ.map (fun ω => ((afterPath t ∘ P.pathAt 0) ω,Y ω)) =
      (P.law 0).prod (μ.map Y) := by
  let F := afterPath t ∘ P.pathAt 0
  have hm := hY.mono (ℱ.le _) le_rfl
  have hf : Measurable F := (afterPath_meas ht).comp (P.pathAt_meas _)
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply (hf.prodMk hm) (hU.prod hV),Measure.prod_prod,
    Measure.map_apply hm hV]
  change μ ((F ⁻¹' U) ∩ (Y ⁻¹' V)) = _
  rw [← Measure.restrict_apply (hf hU),← Measure.map_apply hf hU,
    P.future_restrict ht 0 (hY hV),Measure.smul_apply]
  exact mul_comm _ _

theorem Process.no_future_tie (P : Process μ ℱ B) (hs : 0 ≤ s) (ht : s < t)
    {Y : Ω → ℝ} (hy : Measurable[ℱ s] Y)
    {Z : BrownianPath → ℝ} (hz : Measurable Z) :
    ∀ᵐ ω ∂μ, Y ω - B t ω ≠ Z (afterPath t (P.pathAt 0 ω)) := by
  let A := fun ω => Y ω - B t ω
  let F := afterPath t ∘ P.pathAt 0
  have h₀ := hs.trans ht.le
  have hf : Measurable F := (afterPath_meas h₀).comp (P.pathAt_meas _)
  have ha : Measurable[ℱ t] A :=
    (hy.mono (ℱ.mono ht.le) le_rfl).sub (P.adapted t h₀)
  have hm := ha.mono (ℱ.le _) le_rfl
  have hd : MeasurableSet {p : BrownianPath × ℝ | p.2 ≠ Z p.1} :=
    (measurableSet_eq_fun measurable_snd (hz.comp measurable_fst)).compl
  have hh : ∀ᵐ p ∂μ.map (fun ω => (F ω,A ω)), p.2 ≠ Z p.1 := by
    rw [P.after_pair h₀ ha]
    refine (Measure.ae_prod_iff_ae_ae hd).mpr (Eventually.of_forall fun f => ?_)
    refine (ae_map_iff hm.aemeasurable (show MeasurableSet {a : ℝ | a ≠ Z f} from
      (measurableSet_singleton _).compl)).mpr ?_
    filter_upwards [Depth.no_predict P hs ht (hy.sub (measurable_const (a:=Z f)))] with ω hω
    exact fun he => hω (by change Y ω - B t ω = _ at he; linarith)
  exact (ae_map_iff (hf.prodMk hm).aemeasurable hd).mp hh

assert_kernel_only Process.no_future_tie
end TetraStereo.Engine.RingSaddle.Wiener
