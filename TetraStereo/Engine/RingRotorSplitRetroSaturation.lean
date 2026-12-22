import TetraStereo.Engine.RingRotorSplitRetroTriple

/-! # The joint fixed-time saturation law under a clock invariance principle -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Wiener
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {ν : Measure Ω'} {ℋ : Filtration ℝ m'}
    {B : ℝ → Ω' → ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ℓ : ℕ → ℝ} {u k : ℝ}

local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

/-- At n = floor(u L²/v), the retained share, online certificate and same-prefix
gain at amplitude divided by k converge jointly.  The output lives on the
actual symmetric calibration.  Only the log-clock law is assumed to converge. -/
theorem Online.saturation_law (H : Online μ ℱ X K v) (P : Process ν ℋ B)
    (ha : 0 ≤ a) (ha' : a < 1) (hu : 0 < u)
    (hl : Tendsto ℓ atTop atTop) (hs : ∀ n, 0 < ℓ n)
    (hi : Response.Interpolates (fun _ ω i => X i ω) U ℓ v)
    (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩)) (hk : 0 < k) :
    Tendsto (β := ProbabilityMeasure (ℝ × ℝ × ℝ))
      (fun n => ⟨μ.map (triple X a (ℓ n) v u k), Measure.isProbabilityMeasure_map
        (H.triple_meas a (ℓ n) u k).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (fun ω => tripleLimit (track B ω) u k),
        Measure.isProbabilityMeasure_map (limit_meas P u k)⟩) := by
  let G := fun _ : ℕ => {ω | ∀ j, |X j ω| ≤ K}
  have W : WeakInput μ ν U Z G := ⟨hm,hm',hLaw,fun _ => H.toClock.ae_bound⟩
  have hy (n : ℕ) : Measurable (share X a (ℓ n) v u) := share_meas H.measurable _ _ _ _
  have iy (n : ℕ) := unit_int (μ := μ) (hy n).aemeasurable (share_mem X ha ha' (ℓ n) v u)
  have iy' := unit_int ((bit_meas u).comp_aemeasurable P.maximum_duration.1.aemeasurable)
    (fun _ => bit_mem _ _)
  have hc : CostLimit μ ν U Z G (fun n => triple X a (ℓ n) v u k)
      (fun ω => tripleLimit (track B ω) u k) (fun n ω => 1-share X a (ℓ n) v u ω)
      (fun ω => 1-bit u (unitMaximumTime B ω)) := by
    refine ⟨fun n => (H.triple_meas _ _ _ _).aemeasurable,limit_meas P u k,
      fun n => (measurable_const.sub (hy n)).aemeasurable,
      Eventually.of_forall fun n => (integrable_const _).sub (iy n),
      (integrable_const _).sub iy',
      fun n => Eventually.of_forall fun ω => sub_nonneg.mpr (share_mem X ha ha' _ _ _ _).2,
      Eventually.of_forall fun ω => sub_nonneg.mpr (bit_mem _ _).2,
      H.deficit_limit P ha ha' hu hl hs hi hz hm hm' hLaw,?_⟩
    filter_upwards [P.path,hz,P.no_delay zero_lt_one,maximum_positive P zero_lt_one,
      hit_diffuse P u,peak_diffuse P hu.le] with ω hf he hd hp ht hx
    intro n hn w hw hconv
    have h : Response.Clock.Tracks (track B ω) (fun i j => pos X j (w i)) (ℓ ∘ n) v :=
      Response.on_nodes hi H.nondegenerate hl hs hn (w := w) he hconv
    exact triple_compare ha ha' hf hd hp (K := K) hw h hu ht hx hk
  exact hc.weak W

assert_kernel_only Online.saturation_law

end TetraStereo.Engine.RingSaddle.Depth
