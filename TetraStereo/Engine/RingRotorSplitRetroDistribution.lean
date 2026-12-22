import TetraStereo.Engine.RingRotorSplitRetroPrice

/-! # Joint law of any finite family of retrospective and online molecular clocks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Wiener
variable {ι Ω' : Type*} [Fintype ι] {b : ι → ℝ} [m' : MeasurableSpace Ω']
    {ν : Measure Ω'} {ℋ : Filtration ℝ m'} {B : ℝ → Ω' → ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {ℓ : ℕ → ℝ} {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

/-- Transfer from the ordinary functional invariance principle alone.
The limiting Brownian motion and observed schedule may live on different spaces.
No distributional or moment hypothesis on either stopping time is used. -/
theorem Online.stopping_law (H : Online μ ℱ X K v) (P : Process ν ℋ B)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : ∀ j, 0 < b j) (hb' : ∀ j, b j < 1)
    (hl : Tendsto ℓ atTop atTop) (hs : ∀ n, 0 < ℓ n)
    (hu : Response.Interpolates (fun _ ω i => X i ω) U ℓ v)
    (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩)) :
    Tendsto (β := ProbabilityMeasure (ι → ℝ × ℝ))
      (fun n => ⟨μ.map (timeArray X a v b (ℓ n)), Measure.isProbabilityMeasure_map
        (H.array_meas ha ha' hb' (ℓ n)).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (brownianArray B), Measure.isProbabilityMeasure_map (brownian_meas P)⟩) := by
  let G := fun _ : ℕ => {ω | ∀ j, |X j ω| ≤ K}
  have W : WeakInput μ ν U Z G := ⟨hm,hm',hLaw,fun _ => H.toClock.ae_bound⟩
  let z := fun n => timeArray X a v b (ℓ n)
  let z' := brownianArray (ι := ι) B
  have hc : CostLimit μ ν U Z G z z'
      (fun n ω => sumTimes (z n ω)) (fun ω => sumTimes (z' ω)) := by
    refine ⟨fun n => (H.array_meas ha ha' hb' (ℓ n)).aemeasurable,brownian_meas P,
      fun n => (sumTimes_meas.comp (H.array_meas ha ha' hb' (ℓ n))).aemeasurable,
      (hl.eventually (H.array_price ha ha' hb hb')).mono (fun _ h => h.1),
      (brownian_price P).1,?_,?_,(H.price_limit P ha ha' hb hb').comp hl,?_⟩
    · intro n
      refine Eventually.of_forall fun ω => Finset.sum_nonneg fun j _ => ?_
      have hv := H.nondegenerate
      simp only [z,timeArray,normalizedPair,normalizedTime]
      positivity
    · filter_upwards [P.path] with ω hf
      exact Finset.sum_nonneg fun _ _ => add_nonneg (peak_window hf).1 (hf.hit_nonneg 1)
    · filter_upwards [P.path,hz] with ω hf he
      intro n hn w hw ht ε heps
      have h : Response.Clock.Tracks (track B ω) (fun i j => pos X j (w i)) (ℓ ∘ n) v :=
        Response.on_nodes hu H.nondegenerate hl hs hn (w := w) he ht
      refine dist_sumTimes (z := fun i => z (n i) (w i)) (z' := z' ω) ?_ ε heps
      intro j t hu s hs
      exact stopping_pair_lower ha ha' (hb j) (hb' j) hf (K := K) hw h hu hs
  exact hc.weak W

assert_kernel_only Online.stopping_law

end TetraStereo.Engine.RingSaddle.Depth
