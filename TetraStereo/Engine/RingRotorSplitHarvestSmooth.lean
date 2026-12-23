import TetraStereo.Engine.RingRotorSplitHarvestCusp

/-! # Uniform refill under arbitrary deterministic Gaussian smoothing -/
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

theorem cusp_refill (P : Robust.Cusp) {s : ℕ → ℝ}
    (hi : iIndepFun (fun j (w : Bath (Fin 2)) => w j) μ)
    (hm : ∀ j : Fin 2 × ℕ, μ.map (fun w => w j) = P.noise (s j.2)) :
    Refill μ := by
  haveI := P.normalized (measurable_pi_apply (0,0)) (hm (0,0))
  refine ⟨hi,fun β hβ => ?_⟩
  obtain ⟨c,hc,h⟩ := fixed_lower (cusp_dominates P) hβ
  refine ⟨c,hc,fun n E hE hq => ?_⟩
  have he : μ.map (fun w => unpack w n) = Measure.pi (fun _ : Fin 2 => P.noise (s n)) := by
    have hi' := hi.precomp (g := fun i : Fin 2 => (i,n))
      (fun _ _ h => congrArg Prod.fst h)
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (measurable_pi_apply (i,n)).aemeasurable)] at hi'
    simpa only [unpack,hm] using hi'
  have hsm : Measurable (smoothRow (s n)) := by unfold smoothRow; fun_prop
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [he,← smooth_law,Measure.map_apply hsm hE,Measure.prod_apply_symm (hsm hE)]
  calc
    _ = ∫⁻ _ : Fin 2 → ℝ, ENNReal.ofReal c ∂white (Fin 2) := by simp
    _ ≤ _ := lintegral_mono fun z => ENNReal.ofReal_le_of_le_toReal
      (h _ (hq (fun i => s n * z i)))

assert_kernel_only cusp_refill
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
