import TetraStereo.Engine.RingRotorSplitRetroPair
import TetraStereo.Engine.RingRotorSplitRetroArray

/-! # The expected sum of normalized stopping times matches the Brownian sum -/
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

def timeArray (X : ℕ → Ω → ℝ) (a v : ℝ) (b : ι → ℝ) (L : ℝ) (ω : Ω) (j : ι) :=
  normalizedPair X a (b j) v L ω

def brownianArray (B : ℝ → Ω' → ℝ) (ω : Ω') (_ : ι) := (unitMaximumTime B ω,time B 1 ω)

theorem sumTimes_meas : Measurable (sumTimes (ι := ι)) := by
  unfold sumTimes
  fun_prop

theorem normalizedTime_meas {W : ℝ → Ω → ℕ} (hm : Measurable (W L)) (v : ℝ) :
    Measurable (normalizedTime v W L) := by
  unfold normalizedTime
  exact (measurable_const.mul ((measurable_from_nat (f := fun i : ℕ => (i:ℝ))).comp hm)).div_const _

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem Online.array_meas (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb' : ∀ j, b j < 1) (L : ℝ) :
    Measurable (timeArray X a v b L) := by
  apply measurable_pi_lambda
  intro j
  exact (normalizedTime_meas (W := hindsight X a (b j))
    (retro_meas H.measurable ha ha' (hb' j) L) v).prodMk
    (normalizedTime_meas (W := firstCert X a (b j)) (H.online_cert ha ha' (hb' j) L).meas v)

theorem brownian_meas (P : Process ν ℋ B) :
    AEMeasurable (brownianArray (ι := ι) B) ν :=
  aemeasurable_pi_iff.mpr fun _ => P.maximum_duration.1.aemeasurable.prodMk
    (P.range_square zero_le_one).1.aemeasurable

theorem brownian_price (P : Process ν ℋ B) :
    Integrable (fun ω => sumTimes (brownianArray (ι := ι) B ω)) ν ∧
    (∫ ω, sumTimes (brownianArray (ι := ι) B ω) ∂ν) = ∑ _ : ι, ((1:ℝ)/3+1/2) := by
  obtain ⟨hi,he⟩ := P.maximum_duration
  have ht := (P.range_square zero_le_one).1
  simp only [sumTimes,brownianArray]
  refine ⟨integrable_finset_sum _ (fun _ _ => hi.add ht),?_⟩
  rw [integral_finset_sum (Finset.univ : Finset ι) (f := fun _ ω => unitMaximumTime B ω + time B 1 ω) (fun _ _ => hi.add ht)]
  simp only [integral_add hi ht,he,P.duration zero_lt_one,one_pow]

theorem Online.array_price (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : ∀ j, 0 < b j) (hb' : ∀ j, b j < 1) :
    ∀ᶠ L in atTop, Integrable (fun ω => sumTimes (timeArray X a v b L ω)) μ ∧
    (∫ ω, sumTimes (timeArray X a v b L ω) ∂μ) =
      ∑ j, (mean μ v (hindsight X a (b j)) L + mean μ v (firstCert X a (b j)) L) := by
  have hi : ∀ᶠ L in atTop, ∀ j,
      Integrable (normalizedTime v (hindsight X a (b j)) L) μ ∧
      Integrable (normalizedTime v (firstCert X a (b j)) L) μ := by
    apply eventually_all.mpr
    intro j
    obtain ⟨_,_,he⟩ := H.cert_upper ha ha' (hb j) (hb' j)
    filter_upwards [H.retro_int ha ha' (hb j) (hb' j),he] with L hi ht
    exact ⟨(hi.const_mul v).div_const _,(ht.1.const_mul v).div_const _⟩
  filter_upwards [hi] with L h
  simp only [sumTimes,timeArray,normalizedPair]
  refine ⟨integrable_finset_sum _ (fun j _ => (h j).1.add (h j).2),?_⟩
  rw [integral_finset_sum _ (f := fun j ω => normalizedTime v (hindsight X a (b j)) L ω +
    normalizedTime v (firstCert X a (b j)) L ω) (fun j _ => (h j).1.add (h j).2)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_add (h j).1 (h j).2]
  simp only [mean,normalizedTime,integral_div,integral_const_mul]

theorem Online.price_limit (H : Online μ ℱ X K v) (P : Process ν ℋ B)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : ∀ j, 0 < b j) (hb' : ∀ j, b j < 1) :
    Tendsto (fun L => ∫ ω, sumTimes (timeArray X a v b L ω) ∂μ) atTop
      (𝓝 (∫ ω, sumTimes (brownianArray (ι := ι) B ω) ∂ν)) := by
  rw [(brownian_price P (ι := ι)).2]
  refine Tendsto.congr' ?_ (tendsto_finset_sum _ fun j _ =>
    (H.retro_mean ha ha' (hb j) (hb' j)).add (H.cert_mean ha ha' (hb j) (hb' j)))
  filter_upwards [H.array_price ha ha' hb hb'] with L h
  exact h.2.symm

assert_kernel_only Online.price_limit

end TetraStereo.Engine.RingSaddle.Depth
