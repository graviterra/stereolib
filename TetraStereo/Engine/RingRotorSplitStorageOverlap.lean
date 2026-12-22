import TetraStereo.Engine.RingRotorSplitStorageUnite

/-! # The converse finite-cell overlap and singularity criterion for mixed records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (D : Device ι)

omit [Fintype ι] in
lemma reportPrefix_meas (hm : S.Regular) (u : Phase ι) (m : ℕ) :
    Measurable (D.reportPrefix S u m) := by
  have h : Measurable (fun x : Kicks ι × Kicks ι => trace S u (m+1) x.1) :=
    (trace_meas S hm (m+1)).comp ((measurable_const (a := u)).prodMk measurable_fst)
  exact D.sensor.meas.comp (h.prodMk measurable_snd)

lemma prefix_class (hm : S.Regular) (u : Phase ι) (m : ℕ) :
    Class (D.law S u) ((Sensor.bath (draws ι) ι).map (D.reportPrefix S u m)) := by
  obtain ⟨h₁,h₂⟩ := pack_class S u hm (m+1)
  have hh : Class (((white (ι × ℕ)).map (pack S u (m+1))).prod (draws ι))
      (Sensor.bath (draws ι) ι) := ⟨h₁.prod .rfl,h₂.prod .rfl⟩
  have h := hh.push (D.reportPrefix_meas hm u m)
  have he := Measure.map_prod_map (white (ι × ℕ)) (draws ι)
    (pack_meas S u hm (m+1)) measurable_id
  rw [Measure.map_id] at he
  rw [he,Measure.map_map (D.reportPrefix_meas hm u m)
    ((pack_meas S u hm (m+1)).prodMap measurable_id)] at h
  have hp : D.reportPrefix S u m ∘ Prod.map (pack S u (m+1)) id = D.sensor.output S u := by
    funext x
    simp [reportPrefix,Sensor.output,trace_pack]
  rw [hp] at h
  exact h

/-- Attainability in finitely many open cells precludes singularity
without either a width summability or a visibility assumption. -/
theorem overlap (H : CompactSteps S) (hi : Invertible S) (u v : Phase ι)
    (hd : mid S 0 v - mid S 0 u ∈ (D.cells H.opened).differences) :
    ¬ D.law S u ⟂ₘ D.law S v := by
  obtain ⟨m,h⟩ := D.matching_reports H hi u v hd
  intro hs
  have h' := hs.mono_ac (D.prefix_class H.regular u m).2 (D.prefix_class H.regular v m).2
  obtain ⟨E,hE,h₁,h₂⟩ := h'
  rw [Measure.map_apply (D.reportPrefix_meas H.regular u m) hE] at h₁
  rw [Measure.map_apply (D.reportPrefix_meas H.regular v m) hE.compl] at h₂
  obtain ⟨x,y,hx,hy,he⟩ := h (fun x => D.reportPrefix S u m x ∉ E)
    (fun y => D.reportPrefix S v m y ∉ Eᶜ) (by simpa [ae_iff] using h₁)
    (by simpa [ae_iff] using h₂)
  exact hy (show D.reportPrefix S v m y ∉ E by rwa [← he])

/-- At finite weighted width and divergent energy this classifies
singularity for the actual reports, including any mixture of reporting modes. -/
theorem singular_iff (H : CompactSteps S) (hi : Invertible S)
    (h : ¬ Summable (fun n => scale S (n+1) ^ 2))
    (hs : Summable (fun n => D.mesh n / |scale S (n+1)|)) (u v : Phase ι) :
    D.law S u ⟂ₘ D.law S v ↔ mid S 0 v - mid S 0 u ∉ (D.cells H.opened).differences :=
  ⟨fun hm hd => D.overlap H hi u v hd hm, D.separation H h hs u v⟩

assert_kernel_only prefix_class
assert_kernel_only overlap
assert_kernel_only singular_iff
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
