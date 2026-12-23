import TetraStereo.Engine.RingRotorSplitMatrixRotPut

/-! # Null events after an arbitrary finite prefix of physical positions -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)

open GaussianBound
open Split.Storage (Class white_volume)
open Split.Storage.Device (putRow put_meas)


lemma meas_fiber {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] {P : X → Y → Prop} (hP : MeasurableSet {z : X × Y | P z.1 z.2}) :
    MeasurableSet {x | ∀ᵐ y ∂ν, P x y} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=ν) hP.compl) measurable_const

variable {κ : ℝ} {s : ℕ → ℝ} [IsProbabilityMeasure μ] (hμ : Admits μ κ s)
include hμ

theorem steer_ae (S : Model (Fin 2)) (x : Phase (Fin 2)) (n : ℕ) (P : Noise → Prop)
    (hm : MeasurableSet {w | P w}) :
    (∀ᵐ w ∂μ, P w) ↔ ∀ᵐ q ∂W, ∀ᵐ w ∂μ, P (steering S x q w n) := by
  induction n generalizing P with
  | zero => simp [steering]
  | succ n ih =>
    have hf := fresh hμ S x n P hm
    have hu (v : Lab) : MeasurableSet {w | P (forceOne S x n w v)} :=
      ((forceOne_meas S x n).comp (measurable_id.prodMk measurable_const)) hm
    have h : MeasurableSet {q | ∀ᵐ w ∂μ, P (steering S x q w (n+1))} :=
      meas_fiber ((steer_meas x (n+1)) hm)
    rw [hf,← redraw_row n,ae_map_iff (put_meas n).aemeasurable h,
      Measure.ae_prod_iff_ae_ae (p := fun t => ∀ᵐ w ∂μ, P (steering S x (putRow n t) w (n+1)))
        ((put_meas n) h),
      Measure.ae_ae_comm (p := fun q v => ∀ᵐ w ∂μ, P (steering S x (putRow n (q,v)) w (n+1)))
        ((put_meas n) h)]
    simp only [steer_put]
    exact eventually_congr (Eventually.of_forall fun v => ih (fun w => P (forceOne S x n w v)) (hu v))

assert_kernel_only steer_ae
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
