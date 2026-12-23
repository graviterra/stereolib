import TetraStereo.Engine.RingRotorSplitHarvestSwap

/-! # Weighted accumulation from uniform conditional row probabilities -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
open GaussianBound
open Split.Storage (unpack refresh refresh_meas nearest nearest_meas white_row)
open Split.Storage.Device (resample putRow put_meas earned waiting wait_eq waiting_meas spending
  close_grid mass cube cube_spending)

variable {μ : Measure (Bath (Fin 2))} [IsProbabilityMeasure μ]

theorem Refill.coin (h : Refill μ) {n : ℕ} {W E : Set (Bath (Fin 2))}
    (hw : MeasurableSet W) (he : MeasurableSet E)
    {c : ℝ} (hc : 0 < c)
    (hstay : ∀ w ∈ W, ∀ q, putRow n (w,q) ∈ W)
    (hgood : ∀ w ∈ W,
      c ≤ (μ.map (fun u => unpack u n)).real {q | putRow n (w,q) ∈ E}) :
    c * μ.real W ≤ μ.real (W ∩ E) := by
  let ν := μ.map (fun u => unpack u n)
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (show Measurable (fun u : Bath (Fin 2) => unpack u n)
      by unfold unpack; fun_prop).aemeasurable
  have hm := (put_meas (ι := Fin 2) n) (hw.inter he)
  have hmass : μ (W ∩ E) = (μ.prod ν) (putRow n ⁻¹' (W ∩ E)) := by
    exact (congrArg (fun η : Measure (Bath (Fin 2)) => η (W ∩ E)) (h.replace n)).symm.trans
      (Measure.map_apply (put_meas n) (hw.inter he))
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ (W ∩ E))).mp
  rw [hmass,Measure.prod_apply hm,ENNReal.ofReal_mul hc.le,ofReal_measureReal,
    ← setLIntegral_const]
  refine le_trans (setLIntegral_mono' hw ?_) (setLIntegral_le_lintegral _ _)
  intro w hW
  refine (ENNReal.ofReal_le_of_le_toReal (hgood w hW)).trans (measure_mono ?_)
  exact fun q hq => ⟨hstay w hW q,hq⟩

theorem Refill.spend (h : Refill μ) {s : ℕ → ℝ} {E : ℕ → Set (Bath (Fin 2))}
    (hs : ∀ n, 0 ≤ s n) (hd : ¬ Summable s)
    (hm : ∀ n, MeasurableSet (E n))
    (hpast : ∀ n w q, ∀ j < n, w ∈ E j ↔ putRow n (w,q) ∈ E j)
    {β : ℝ} (hb : 0 < β)
    (hu : ∀ n, 0 < s n → ∀ w z,
      β ≤ (white (Fin 2)).real {q | putRow n (w,q+z) ∈ E n}) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᵐ w ∂μ, ∃ n, B < earned E s n w := by
  apply spending _ _ _ _ hs hB hm hd
  obtain ⟨c,hc,hc'⟩ := h.2 β hb
  intro p hp
  refine ⟨c*p,mul_pos hc hp,fun n hn hw => ?_⟩
  refine (mul_le_mul_of_nonneg_left hw hc.le).trans
    (h.coin (n := n) (waiting_meas _ _ _ hm n) (hm n) hc ?_ ?_)
  · exact fun w hw q => (wait_eq (n := n) (E := E) (s := s) (B := B)
      (x := w) (y := putRow n (w,q)) (hpast n w q)).mp hw
  exact fun w _ => hc' n _ (((put_meas n).comp
    (measurable_const.prodMk measurable_id)) (hm n)) (hu n hn w)

assert_kernel_only Refill.spend
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
