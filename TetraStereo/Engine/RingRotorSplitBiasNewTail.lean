import TetraStereo.Engine.RingRotorSplitBiasNewOffsetScore

/-! # Deterministic-time past events and future increments -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a : ℝ} {E : Set Ω}

def tailDrift (B : ℝ → Ω → ℝ) (k a u : ℝ) (ω : Ω) :=
  k*u + (B (a+u) ω - B a ω)

def shiftedHistory (ℱ : Filtration ℝ m) (a : ℝ) : Filtration ℝ m where
  seq t := ℱ (a+t)
  mono' _ _ h := ℱ.mono (by gcongr)
  le' _ := ℱ.le _

omit [IsProbabilityMeasure μ] in
theorem Process.tail_adapted (P : Process μ ℱ B) (k : ℝ) (ha : 0 ≤ a)
    (u : ℝ) (hu : 0 ≤ u) :
    Measurable[shiftedHistory ℱ a u] (tailDrift B k a u) :=
  measurable_const.add ((P.adapted _ (add_nonneg ha hu)).sub
    ((P.adapted _ ha).mono (ℱ.mono (le_add_of_nonneg_right hu)) le_rfl))

theorem Process.tail_product (P : Process μ ℱ B) (hs : 0 ≤ s) (hst : s ≤ t)
    {α : Type*} [MeasurableSpace α] {Y : Ω → α} (hy : Measurable[ℱ s] Y)
    (hE : MeasurableSet[ℱ s] E) (k : ℝ) :
    (μ.restrict E).map (fun ω => (Y ω, k*(t-s)+(B t ω-B s ω))) =
      ((μ.restrict E).map Y).prod ((gaussianReal 0 (t-s).toNNReal).withDensity (density k (t-s))) := by
  let D := fun z : ℝ => k*(t-s)+z
  have hd : Measurable D := measurable_const.add measurable_id
  have hm := hy.mono (ℱ.le _) le_rfl
  have hi := (P.meas (hs.trans hst)).sub (P.meas hs)
  rw [← gaussian_drift _ (sub_nonneg.mpr hst),← P.increments _ _ hs hst,Measure.map_map hd hi]
  apply Measure.ext_prod
  intro U V hU hV
  have hj : Measurable (fun ω => (Y ω, k*(t-s)+(B t ω-B s ω))) := hm.prodMk (hd.comp hi)
  rw [Measure.map_apply hj (hU.prod hV),
    Measure.prod_prod,Measure.map_apply hm hU,Measure.map_apply (hd.comp hi) hV,
    Measure.restrict_apply (hm hU)]
  let I := fun ω => B t ω-B s ω
  change μ.restrict E ((Y ⁻¹' U) ∩ (I ⁻¹' (D ⁻¹' V))) = μ (Y ⁻¹' U ∩ E) * μ (I ⁻¹' (D ⁻¹' V))
  rw [Measure.restrict_apply ((hm hU).inter (hi (hd hV))),inter_right_comm]
  let T := (Y ⁻¹' U ∩ E).indicator (fun _ => (1:ℝ))
  have ht : Measurable[ℱ s] T := measurable_const.indicator ((hy hU).inter hE)
  have he : T ⁻¹' {1} = Y ⁻¹' U ∩ E := by ext; simp [T,indicator]
  simpa only [he] using (P.independent _ _ hs hst T ht).measure_inter_preimage_eq_mul
    {1} (D ⁻¹' V) (measurableSet_singleton _) (hd hV)

assert_kernel_only Process.tail_product
end TetraStereo.Engine.RingSaddle.Wiener
