import TetraStereo.Engine.RingRotorSplitStorageAlign

/-! # Infinite weighted width erases all launch differences in mixed reporting laws -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
open scoped NNReal
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (D : Device ι)
variable {L : NNReal} {W : ℝ} (H : CompactSteps S)
  (hl : ∀ n, AntilipschitzWith L (frame S n))
  (ho : ∀ n, Function.Surjective (frame S n))

include H hl ho

lemma fixed_transfer (u v : Phase ι) {J : Finset ℕ}
    (hJ : 4 * (L:ℝ) * ‖mid S 0 v - mid S 0 u‖ < ∑ j ∈ J, D.weight S j)
    (hr : ∀ j ∈ J, 0 < D.radius j) {P : Record ι → Prop}
    (hp : ∀ᵐ r ∂D.law S v, P r) :
    ∀ᵐ x ∂white (ι × ℕ), ∀ᵐ z ∂draws ι,
      (∀ j ∈ J, D.safe (S.positions u x) z j) →
        P (D.sensor.report (S.positions u x,z)) := by
  let m := J.sup id + 1
  have hm : J ⊆ Finset.range m := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have hh := hp.filter_mono (D.prefix_class H.regular v m).2.ae_le
  have hx := Measure.ae_ae_of_ae_prod (ae_of_ae_map
    (D.reportPrefix_meas H.regular v m).aemeasurable hh)
  have hy := D.adjust_trace H hl ho u v hm hJ hr hx
  have hq := ae_of_ae_map (pack_meas S u H.regular (m+1)).aemeasurable
    (hy.filter_mono (pack_class S u H.regular (m+1)).1.ae_le)
  filter_upwards [hq] with x h
  obtain ⟨y,ha,hb,hc⟩ := h
  simp only [trace_pack] at hb hc
  exact D.unchanged (P := P) hr hb hc ha

theorem dominated (hW : ∀ n, D.radius n ≤ W) (u v : Phase ι)
    (hd : ¬ Summable (D.weight S)) : D.law S u ≪ D.law S v := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hμ => ?_
  have hp : ∀ᵐ r ∂D.law S v, r ∈ Aᶜ := by simpa [ae_iff] using hμ
  let B := 4 * (L:ℝ) * ‖mid S 0 v - mid S 0 u‖
  let T := {J : Finset ℕ // B < ∑ j ∈ J, D.weight S j ∧ ∀ j ∈ J, 0 < D.radius j}
  have ht : ∀ᵐ x ∂white (ι × ℕ), ∀ J : T, ∀ᵐ z ∂draws ι,
      (∀ j ∈ J.val, D.safe (S.positions u x) z j) →
        D.sensor.report (S.positions u x,z) ∈ Aᶜ :=
    ae_all_iff.mpr fun J => D.fixed_transfer H hl ho u v J.property.1 J.property.2 hp
  have hc := D.collect H hW u (B := B) (by unfold B; positivity) hd
  have he : ∀ᵐ x ∂Sensor.bath (draws ι) ι, D.sensor.output S u x ∈ Aᶜ := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun x => D.sensor.output S u x ∈ Aᶜ)
      (D.sensor.output_meas H.regular u hA.compl)).mpr
    filter_upwards [ht,Measure.ae_ae_of_ae_prod hc] with x hx hh
    filter_upwards [ae_all_iff.mpr hx,hh] with z hz h
    obtain ⟨J,hJ,hs⟩ := h
    exact hz ⟨J,hJ,fun j hj => (hs j hj).1⟩ (fun j hj => (hs j hj).2)
  rw [law,Sensor.law,Measure.map_apply (D.sensor.output_meas H.regular u) hA]
  simpa [ae_iff] using he

/-- When the sum of mesh divided by absolute drift product diverges,
all mixed report laws share their null sets. Visibility is not assumed. -/
theorem unlimited (hW : ∀ n, D.radius n ≤ W) (u v : Phase ι)
    (hd : ¬ Summable (fun n => D.mesh n / |scale S (n+1)|)) :
    Class (D.law S u) (D.law S v) :=
  ⟨D.dominated H hl ho hW u v hd,D.dominated H hl ho hW v u hd⟩

assert_kernel_only fixed_transfer
assert_kernel_only dominated
assert_kernel_only unlimited

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
