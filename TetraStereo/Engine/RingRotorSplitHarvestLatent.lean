import TetraStereo.Engine.RingRotorSplitMatrixRotDominate
import TetraStereo.Engine.RingRotorSplitStorageSelect

/-! # Uniform lower probability transfer from a fixed latent white row -/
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

def Refill (μ : Measure (Bath (Fin 2))) :=
  iIndepFun (fun j (w : Bath (Fin 2)) => w j) μ ∧
  ∀ β : ℝ, 0 < β → ∃ c > (0:ℝ), ∀ n : ℕ, ∀ E : Set (Fin 2 → ℝ), MeasurableSet E →
    (∀ z : Fin 2 → ℝ, β ≤ (white (Fin 2)).real {q | q+z ∈ E}) →
    c ≤ (μ.map (fun w => unpack w n)).real E

theorem white_refill : Refill (white (Fin 2 × ℕ)) := by
  refine ⟨iIndepFun_infinitePi (P := fun _ => gaussianReal 0 1)
    (X := fun _ (t : ℝ) => t) (fun _ => measurable_id),fun β hβ => ⟨β,hβ,?_⟩⟩
  intro n E _ h
  rw [white_row]
  simpa using h 0

theorem fixed_lower {X : Type*} [MeasurableSpace X] {ν η : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] (h : ν ≪ η) {β : ℝ} (hb : 0 < β) :
    ∃ c > (0:ℝ), ∀ E : Set X, β ≤ ν.real E → c ≤ η.real E := by
  have hi : (∫⁻ x, ν.rnDeriv η x ∂η) ≠ ⊤ := by
    rw [Measure.lintegral_rnDeriv h,measure_univ]
    exact ENNReal.one_ne_top
  obtain ⟨δ,hδ,he⟩ := exists_pos_setLIntegral_lt_of_measure_lt hi
    (ENNReal.ofReal_pos.mpr hb).ne'
  have h₀ : 0 < min δ 1 := lt_min hδ one_pos
  have hf : min δ 1 ≠ ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  refine ⟨_,ENNReal.toReal_pos h₀.ne' hf,fun E hh => ?_⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply le_trans (min_le_left δ 1)
  by_contra! hl
  have hh' := he E hl
  rw [Measure.setLIntegral_rnDeriv h] at hh'
  exact hh'.not_ge ((ENNReal.ofReal_le_ofReal hh).trans_eq
    (ENNReal.ofReal_toReal (measure_ne_top _ _)))

assert_kernel_only white_refill
assert_kernel_only fixed_lower
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
