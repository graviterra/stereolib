import TetraStereo.Engine.RingRotorSplitRetroFixed

/-! # Expected missing information at a deterministic clock time -/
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

theorem unit_int {Y : Ω → ℝ} (hm : AEMeasurable Y μ) (hy : ∀ ω, Y ω ∈ Icc (0:ℝ) 1) :
    Integrable Y μ := by
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
  rw [norm_eq_abs,abs_of_nonneg (hy ω).1]
  exact (hy ω).2

theorem discount_test {p b : ℝ} (hb : b < p) : ∃ β ∈ Ioo (0:ℝ) 1, b < β*p := by
  have h : Tendsto (fun x : ℝ => x*p) (𝓝[<] 1) (𝓝 p) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio 1) (continuous_id.tendsto (1:ℝ))).mul_const p
  obtain ⟨x,hx,hx',hy⟩ := ((h.eventually (lt_mem_nhds hb)).and
    (Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)) self_mem_nhdsWithin)).exists
  exact ⟨x,⟨hx',hy⟩,hx⟩

theorem Online.deficit_limit (H : Online μ ℱ X K v) (P : Process ν ℋ B)
    (ha : 0 ≤ a) (ha' : a < 1) (hu : 0 < u)
    (hl : Tendsto ℓ atTop atTop) (hs : ∀ n, 0 < ℓ n)
    (hi : Response.Interpolates (fun _ ω i => X i ω) U ℓ v)
    (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩)) :
    Tendsto (fun n => ∫ ω, 1-share X a (ℓ n) v u ω ∂μ) atTop
      (𝓝 (∫ ω, 1-bit u (unitMaximumTime B ω) ∂ν)) := by
  let y n := share X a (ℓ n) v u
  let y' := fun ω => bit u (unitMaximumTime B ω)
  have hy (n : ℕ) (ω : Ω) : y n ω ∈ Icc (0:ℝ) 1 := share_mem X ha ha' _ _ _ _
  have hy' (ω : Ω') : y' ω ∈ Icc (0:ℝ) 1 := bit_mem _ _
  have my (n : ℕ) : AEMeasurable (y n) μ := (share_meas H.measurable _ _ _ _).aemeasurable
  have iy (n : ℕ) := unit_int (my n) (hy n)
  have iy' : Integrable y' ν := unit_int ((bit_meas u).comp_aemeasurable P.maximum_duration.1.aemeasurable) hy'
  have sub (n : ℕ) : (∫ ω, 1-y n ω ∂μ) = 1-∫ ω, y n ω ∂μ := by
    rw [integral_sub (integrable_const _) (iy n),integral_const,probReal_univ,one_smul]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let G := fun _ : ℕ => {ω | ∀ j, |X j ω| ≤ K}
    have W : WeakInput μ ν U Z G := ⟨hm,hm',hLaw,fun _ => H.toClock.ae_bound⟩
    refine W.lower (Y := fun n ω => 1-y n ω) (Y' := fun ω => 1-y' ω)
      (fun n => aemeasurable_const.sub (my n))
      (Eventually.of_forall fun n => (integrable_const _).sub (iy n))
      ((integrable_const _).sub iy')
      (fun n => Eventually.of_forall fun ω => sub_nonneg.mpr (hy n ω).2)
      (Eventually.of_forall fun ω => sub_nonneg.mpr (hy' ω).2) ?_ hb
    filter_upwards [P.path,hz,peak_diffuse P hu.le] with ω hf he hn
    intro n hr w hw ht s hs'
    by_cases h : unitMaximumTime B ω < u
    · simp only [y',bit,if_pos h,sub_self] at hs'
      exact Eventually.of_forall fun i => hs'.trans_le (sub_nonneg.mpr (hy _ _).2)
    simp only [y',bit,if_neg h,sub_zero] at hs'
    have htr : Response.Clock.Tracks (track B ω) (fun i j => pos X j (w i)) (ℓ ∘ n) v :=
      Response.on_nodes hi H.nondegenerate hl hs hr (w := w) he ht
    have hzero := share_zero ha ha' hu.le hf (K := K) hw htr ((lt_or_gt_of_ne hn).resolve_left h)
    filter_upwards [hzero.eventually (gt_mem_nhds (sub_pos.mpr hs'))] with i hi'
    exact lt_sub_comm.mp hi'
  · intro b hb
    change (∫ ω, 1-y' ω ∂ν) < b at hb
    rw [integral_sub (integrable_const _) iy',integral_const,probReal_univ,one_smul] at hb
    obtain ⟨β,⟨hb,hb'⟩,hx⟩ := discount_test (show 1-b < ∫ ω, y' ω ∂ν by linarith)
    let J := fun _ : Unit => β
    have W : WeakInput μ ν (fun n => timeArray X a v J (ℓ n)) (brownianArray B)
        (fun _ => univ) :=
      ⟨fun n => (H.array_meas ha ha' (b := J) (fun _ => hb') _).aemeasurable,
       brownian_meas P,H.stopping_law P ha ha' (fun _ => hb) (fun _ => hb') hl hs hi hz hm hm' hLaw,
       fun _ => Eventually.of_forall fun _ => mem_univ _⟩
    have hx' : 1-b < ∫ ω, β*y' ω ∂ν := by rwa [integral_const_mul]
    suffices he : ∀ᶠ n in atTop, 1-b < ∫ ω, y n ω ∂μ by
      filter_upwards [he] with n hn
      change (∫ ω, 1-y n ω ∂μ) < b
      rw [sub]
      linarith
    refine W.lower my (Eventually.of_forall iy) (iy'.const_mul β)
      (fun n => Eventually.of_forall fun ω => (hy n ω).1)
      (Eventually.of_forall fun ω => mul_nonneg hb.le (hy' ω).1) ?_ hx'
    refine Eventually.of_forall fun ω n _ w _ ht t hl' => ?_
    by_cases h : unitMaximumTime B ω < u
    · simp only [y',bit,if_pos h,mul_one] at hl'
      have hh := (continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp ht ())
      filter_upwards [hh.eventually (gt_mem_nhds h)] with i hi'
      exact hl'.trans_le ((share_iff ha ha' hb' H.nondegenerate (hs _) hu.le).mpr hi'.le)
    simp only [y',bit,if_neg h,mul_zero] at hl'
    exact Eventually.of_forall fun i => hl'.trans_le (hy _ _).1

assert_kernel_only Online.deficit_limit

end TetraStereo.Engine.RingSaddle.Depth
