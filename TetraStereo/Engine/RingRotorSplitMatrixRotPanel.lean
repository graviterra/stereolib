import TetraStereo.Engine.RingRotorSplitMatrixRotGate
import TetraStereo.Engine.RingRotorSplitStorageDevice

/-! # Actual rounded and additive reporting in the rotating plane -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

abbrev Panel := Split.Storage.Device (Fin 2)
namespace Panel
variable (D : Panel)


def report (q : Record (Fin 2) × Bath (Fin 2)) (n : ℕ) : Plane :=
  WithLp.toLp 2 (D.sensor.report (fun j => (q.1 j).ofLp,q.2) n)

theorem report_meas : Measurable D.report := by
  have h : Measurable (fun q : Record (Fin 2) => fun n => (q n).ofLp) :=
    measurable_pi_lambda _ fun n => (WithLp.measurable_ofLp _ _).comp (measurable_pi_apply n)
  have h' := D.sensor.meas.comp (h.prodMap measurable_id)
  exact measurable_pi_lambda _ fun n => (WithLp.measurable_toLp _ _).comp
    ((measurable_pi_apply n).comp h')

def bath (μ : Measure (Bath (Fin 2))) := μ.prod (Split.Storage.Device.draws (Fin 2))

def output (S : Model (Fin 2)) (x : Phase (Fin 2)) (w : Bath (Fin 2) × Bath (Fin 2)) :=
  D.report (S.positions x w.1,w.2)

lemma output_meas (x : Phase (Fin 2)) : Measurable (D.output S x) :=
  D.report_meas.comp ((S.measurable_positions x).prodMap measurable_id)

def law (S : Model (Fin 2)) (μ : Measure (Bath (Fin 2))) (x : Phase (Fin 2)) :=
  (bath μ).map (D.output S x)

theorem transfer [IsProbabilityMeasure μ] (G : Gate μ H L p b)
    (x y : Phase (Fin 2)) (hh : L (S.u x) = L (S.u y) ∨ b < p) :
    D.law S μ x ≪ D.law S μ y := by
  have he (z : Phase (Fin 2)) : D.law S μ z =
      ((μ.map (S.positions z)).prod (Split.Storage.Device.draws (Fin 2))).map D.report := by
    have hh' := Measure.map_prod_map μ (Split.Storage.Device.draws (Fin 2))
      (S.measurable_positions z) measurable_id
    rw [Measure.map_id] at hh'
    rw [law,bath,hh',Measure.map_map D.report_meas ((S.measurable_positions z).prodMap measurable_id)]
    rfl
  rw [he,he]
  exact ((G.transfer x y hh).prod (.rfl)).map D.report_meas

def box (n : ℕ) (r : Plane) : Set Plane := WithLp.ofLp ⁻¹' D.cell n r.ofLp

theorem bounded {n : ℕ} {r q : Plane} (h : q ∈ D.box n r) :
    ‖q-r‖ ≤ 2 * D.radius n := by
  have h₀ (i) : ‖(q-r) i‖ ≤ D.radius n :=
    (norm_le_pi_norm (q.ofLp - r.ofLp) i).trans (D.within h)
  have hp := D.nonneg n
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h₀ 0) 2,
    pow_le_pow_left₀ (norm_nonneg _) (h₀ 1) 2]

assert_kernel_only report_meas
assert_kernel_only transfer
assert_kernel_only bounded
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
