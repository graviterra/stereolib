import TetraStereo.Engine.RingRotorSplitStoragePartial

/-! # Bounded reporting errors at finite weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι Ω : Type*} [MeasurableSpace Ω] [Fintype ι] {S : Schedule ι}

namespace Sensor
variable (R : Sensor ι Ω) (τ : Measure Ω)

lemma estimate (B : Budget S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Record ι → ι → ℝ) (m : ℕ), Measurable D ∧ ∀ u, R.bounded τ B u →
    ∀ᵐ x ∂bath τ ι, ∀ i, |D (R.output S u x) i - mid S 0 u i - R.sample S u m x i| ≤ ε := by
  obtain ⟨D,hD,hd⟩ := B.decode
  obtain ⟨m,hm⟩ := B.tail hε
  refine ⟨D,m,hD,fun u hu => ?_⟩
  have hg : ∀ᵐ x ∂bath τ ι, ∀ u : Phase ι, ∀ r, B.Fits (S.positions u x.1) r →
      D r = mid S 0 u + ∑' j, correction S (S.positions u x.1) r j :=
    Measure.quasiMeasurePreserving_fst.ae hd
  filter_upwards [hg,hu] with x hx h i
  rw [hx u _ h,Pi.add_apply,add_sub_cancel_left]
  have hi := hm _ _ h
  exact (norm_le_pi_norm _ i).trans hi

lemma sample_bound (B : Budget S) (u : Phase ι) (hu : R.bounded τ B u) (m : ℕ) (i : ι) :
    ∀ᵐ x ∂bath τ ι, |R.sample S u m x i| ≤ ∑ j ∈ range m, B.allowance j := by
  filter_upwards [hu] with x hx
  have hb : ‖R.sample S u m x‖ ≤ ∑ j ∈ range m, B.allowance j :=
    (norm_sum_le (range m) _).trans (sum_le_sum (fun j _ => B.bound hx j))
  exact (norm_le_pi_norm _ i).trans hb

variable [IsProbabilityMeasure τ]

theorem necessary (B : Budget S) (hc : R.Causal) (u v : Phase ι)
    (hu : R.bounded τ B u) (hv : R.bounded τ B v)
    (hac : R.law τ S u ≪ R.law τ S v) : mid S 0 u = mid S 0 v := by
  funext i
  by_contra h
  obtain ⟨s,hs,hgt⟩ : ∃ s : ℝ, |s| = 1 ∧ s * mid S 0 v i < s * mid S 0 u i := by
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨-1,by norm_num,by linarith⟩
    · exact ⟨1,by norm_num,by linarith⟩
  let ε := (s * mid S 0 u i - s * mid S 0 v i)/4
  obtain ⟨D,m,hD,hd⟩ := R.estimate τ B (show 0 < ε from div_pos (sub_pos.mpr hgt) (by norm_num))
  let H := fun r => s * D r i
  have hH : Measurable H := by unfold H; fun_prop
  have h₁ := hac.map hH
  rw [law,law,Measure.map_map hH (R.output_meas B.regular u),
    Measure.map_map hH (R.output_meas B.regular v)] at h₁
  let P := fun z : ι → ℝ => s * z i
  have hP : Measurable P := by unfold P; fun_prop
  have h₂ := ((R.sample_class τ B.regular hc v m).1.trans
    (R.sample_class τ B.regular hc u m).2).map hP
  rw [Measure.map_map hP (R.sample_meas B.regular v m),
    Measure.map_map hP (R.sample_meas B.regular u m)] at h₂
  haveI : IsProbabilityMeasure (bath τ ι) := by unfold bath; infer_instance
  have ha := no_shift (bath τ ι)
    (hH.comp (R.output_meas B.regular u)) (hH.comp (R.output_meas B.regular v))
    (hP.comp (R.sample_meas B.regular u m)) (hP.comp (R.sample_meas B.regular v m)) h₁ h₂
    (a := s * mid S 0 u i) (b := s * mid S 0 v i) (ε := ε)
    (M := ∑ j ∈ range m, B.allowance j)
  have hm : ∀ᵐ x ∂bath τ ι, |(P ∘ R.sample S v m) x| ≤ ∑ j ∈ range m, B.allowance j := by
    simpa only [Function.comp_apply,P,abs_mul,hs,one_mul] using R.sample_bound τ B v hv m i
  have he : ∀ p, R.bounded τ B p → ∀ᵐ x ∂bath τ ι,
      |(H ∘ R.output S p) x - s * mid S 0 p i - (P ∘ R.sample S p m) x| ≤ ε := by
    intro p hp
    filter_upwards [hd p hp] with x hx
    simpa only [Function.comp_apply,H,P,← mul_sub,abs_mul,hs,one_mul] using hx i
  have hh := ha hm ((he u hu).mono fun x hx => by linarith only [(abs_le.mp hx).1])
    ((he v hv).mono fun x hx => by linarith only [(abs_le.mp hx).2])
  unfold ε at hh
  linarith only [hh,hgt]

theorem incomparable (B : Budget S) (hc : R.Causal) (u v : Phase ι)
    (hu : R.bounded τ B u) (hv : R.bounded τ B v) (h : mid S 0 u ≠ mid S 0 v) :
    ¬ R.law τ S u ≪ R.law τ S v ∧ ¬ R.law τ S v ≪ R.law τ S u :=
  ⟨fun ht => h (R.necessary τ B hc u v hu hv ht),fun ht => h.symm (R.necessary τ B hc v u hv hu ht)⟩

assert_kernel_only necessary
assert_kernel_only incomparable
end Sensor
end TetraStereo.Engine.RingSaddle.Split.Storage
