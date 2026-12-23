import TetraStereo.Engine.RingRotorSplitMatrixRotStitch

/-! # Prefix and suffix null-set criterion for the actual rotating observations -/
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


open Split.Storage.Device (draws)

instance suffix_prob [IsProbabilityMeasure μ] (x : Phase (Fin 2)) (n : ℕ) :
    IsProbabilityMeasure (suffix S μ n x) :=
  letI : IsProbabilityMeasure (μ.map (dropBath n)) :=
    Measure.isProbabilityMeasure_map (measurable_dropBath n).aemeasurable
  Measure.isProbabilityMeasure_map ((later S n).measurable_positions x).aemeasurable

variable {κ : ℝ} {s : ℕ → ℝ} [IsProbabilityMeasure μ] (hμ : Admits μ κ s)
include hμ

theorem path_ae (S : Model (Fin 2)) (x : Phase (Fin 2)) (n : ℕ) (P : Record (Fin 2) → Prop)
    (hm : MeasurableSet {q | P q}) :
    (∀ᵐ w ∂μ, P (S.positions x w)) ↔
    ∀ᵐ q ∂W, ∀ᵐ r ∂suffix S μ n (state S x n q), P (stitch n q r) := by
  rw [steer_ae hμ S x n (fun w => P (S.positions x w)) ((S.measurable_positions x) hm)]
  refine eventually_congr (Eventually.of_forall fun q => ?_)
  let y := state S x n q
  have h : MeasurableSet {r | P (stitch n q r)} := stitch_meas n q hm
  have h' : MeasurableSet {w | P (stitch n q ((later S n).positions y w))} :=
    (later S n).measurable_positions y h
  rw [suffix,ae_map_iff ((later S n).measurable_positions y).aemeasurable h,
    ae_map_iff (measurable_dropBath n).aemeasurable h']
  simp only [stitch_eq,y]

theorem local_ae (x : Phase (Fin 2)) (n : ℕ)
    (P : Record (Fin 2) → Noise → Prop)
    (hm : MeasurableSet {u : Record (Fin 2) × Noise | P u.1 u.2}) :
    (∀ᵐ t ∂bath μ, P (S.positions x t.1) t.2) ↔
    ∀ᵐ q ∂W, ∀ᵐ r ∂suffix S μ n (state S x n q),
      ∀ᵐ z ∂draws (Fin 2), P (stitch n q r) z := by
  have ht : MeasurableSet {u : Noise × Noise | P (S.positions x u.1) u.2} :=
    ((S.measurable_positions x).prodMap measurable_id) hm
  rw [bath,Measure.ae_prod_iff_ae_ae ht]
  exact path_ae hμ S x n (fun q => ∀ᵐ z ∂draws (Fin 2), P q z) (meas_fiber hm)

theorem law_ae (x : Phase (Fin 2)) (n : ℕ) {A : Set (Record (Fin 2))} (hA : MeasurableSet A) :
    (∀ᵐ r ∂D.law S μ x, r ∈ A) ↔
    ∀ᵐ q ∂W, ∀ᵐ r ∂suffix S μ n (state S x n q),
      ∀ᵐ z ∂draws (Fin 2), D.report (stitch n q r,z) ∈ A := by
  rw [law,ae_map_iff (p:=fun y => y ∈ A) (D.output_meas x).aemeasurable hA]
  exact local_ae hμ x n (fun q z => D.report (q,z) ∈ A) (D.report_meas hA)

assert_kernel_only path_ae
assert_kernel_only local_ae
assert_kernel_only law_ae
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
