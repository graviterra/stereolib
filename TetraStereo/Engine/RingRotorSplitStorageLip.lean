import TetraStereo.Engine.RingRotorSplitStorageRow
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} [Fintype ι] {K L : NNReal}

/-- The two Lipschitz bounds permit the transfer of null sets in both directions.
The finite-dimensional Hausdorff measure for the sup norm equals volume. -/
theorem bilip {F : (ι → ℝ) → (ι → ℝ)}
    (hl : LipschitzWith K F) (ha : AntilipschitzWith L F) (ho : Function.Surjective F) :
    Class (volume.map F) volume := by
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
    rw [Measure.map_apply hl.continuous.measurable hs]
    have hb := ha.hausdorffMeasure_preimage_le
      (show (0:ℝ) ≤ (Fintype.card ι : ℝ) by positivity) s
    rw [hausdorffMeasure_pi_real,h,mul_zero] at hb
    exact nonpos_iff_eq_zero.mp hb
  · refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
    rw [Measure.map_apply hl.continuous.measurable hs] at h
    have hb := hl.hausdorffMeasure_image_le
      (show (0:ℝ) ≤ (Fintype.card ι : ℝ) by positivity) (F ⁻¹' s)
    rw [Set.image_preimage_eq s ho,hausdorffMeasure_pi_real,h,mul_zero] at hb
    exact nonpos_iff_eq_zero.mp hb

theorem translate {F : (ι → ℝ) → (ι → ℝ)} (n : ℕ) (z : ι → ℝ)
    (hl : LipschitzWith K F) (ha : AntilipschitzWith L F) (ho : Function.Surjective F) :
    Class ((white (ι × ℕ)).map (fun w => z + F (unpack w n))) volume := by
  have hu : Measurable (fun w : Kicks ι => unpack w n) := by unfold unpack; fun_prop
  have hm := hl.continuous.measurable
  have hz : Measurable (z + ·) := by fun_prop
  have hh := ((white_volume.push hm).via (bilip hl ha ho)).push hz
  rw [show (volume : Measure (ι → ℝ)).map (z + ·) = volume from
    Measure.IsAddLeftInvariant.map_add_left_eq_self _,← white_row n,Measure.map_map hm hu,
    Measure.map_map hz (hm.comp hu)] at hh
  exact hh

variable (S : Schedule ι) (n : ℕ)

def project (x : ι → ℝ) (i : {i // S.visible i}) := x i / scale S (n+1)

lemma row_class (u : Phase ι) (ha : ∀ n, S.a n ≠ 0)
    (hl : LipschitzWith K (frame S n)) (hb : AntilipschitzWith L (frame S n))
    (ho : Function.Surjective (frame S n)) :
    Class ((white (ι × ℕ)).map (fun w => statistic S {n} (u,w))) (volume.map (project S n)) := by
  let z := fun i => scale S (n+1) * mid S 0 u i
  have hp : Measurable (project S n) := by unfold project; fun_prop
  have hm := hl.continuous.measurable
  have hu : Measurable (fun w : Kicks ι => unpack w n) := by unfold unpack; fun_prop
  have hh := (translate n z hl hb ho).push hp
  rw [Measure.map_map hp (show Measurable (fun w : Kicks ι => z + frame S n (unpack w n)) from
    measurable_const.add (hm.comp hu))] at hh
  have he : (fun w => statistic S {n} (u,w)) =
      project S n ∘ (fun w => z + frame S n (unpack w n)) := by
    funext w i
    simp [statistic,residue,term,project,z,add_div,scale_ne S ha]
  rw [he]
  exact hh

assert_kernel_only bilip
assert_kernel_only row_class
end TetraStereo.Engine.RingSaddle.Split.Storage
