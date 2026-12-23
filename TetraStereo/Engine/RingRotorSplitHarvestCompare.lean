import TetraStereo.Engine.RingRotorSplitHarvestSafe

/-! # Uniform two-sided comparison of the actual projected oscillations to the power widths -/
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

variable {S : Model (Fin 2)} {ρ α σ h W p : ℝ} {axis : ℕ → Plane}

variable {a : Plane} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
  (J : Joint H a L) {C c : ℝ} (F : Regular S C)
  (hc : 0 < c)
  (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
include J F hc ht

theorem comparable :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ D : Panel, ∀ n,
      l * D.width p n ≤ D.osc H L n ∧ D.osc H L n ≤ u * D.width p n := by
  let f := fun n : ℕ => ‖S.P (n+1) a‖ * ((n+1:ℕ):ℝ)^(p/2)
  have hf : Tendsto f atTop (𝓝 (Real.sqrt c)) := mesh_scale ht
  obtain ⟨M,hM⟩ := hf.bddAbove_range
  obtain ⟨N,hN⟩ := (hf.inv₀ (Real.sqrt_pos.mpr hc).ne').bddAbove_range
  obtain ⟨A,hA,ha,_⟩ := J.uniform
  have hp (n) : 0 < f n := mul_pos (H.nonzero _ J.ne) (by positivity)
  have hm (n) : f n ≤ M := hM (mem_range_self n)
  have hn (n) : (f n)⁻¹ ≤ N := hN (mem_range_self n)
  have hM' := (hp 0).trans_le (hm 0)
  have hN' := (inv_pos.mpr (hp 0)).trans_le (hn 0)
  have hC := F.pos
  refine ⟨(M*(2*C))⁻¹,4*C*A*N,by positivity,by positivity,fun D n => ?_⟩
  have hy := H.nonzero (n+1) J.ne
  have hw := D.width_nonneg p n
  have eq : D.width p n = f n * (D.radius n / ‖S.P (n+1) a‖) := by
    unfold width f
    field_simp
  constructor
  · rw [inv_mul_le_iff₀ (by positivity : 0 < M*(2*C)),eq,mul_assoc M]
    exact mul_le_mul (hm n) (osc_lower J D F n) (div_nonneg (D.nonneg _) hy.le) hM'.le
  · have hv : D.radius n / ‖S.P (n+1) a‖ ≤ N * D.width p n := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hn n) hw)
      rw [eq,inv_mul_cancel_left₀ (hp n).ne']
    refine (D.osc_upper F n).trans ?_
    calc
      _ ≤ 4*C*(D.radius n*(A / ‖S.P (n+1) a‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (ha _).2 (D.nonneg _)) (by positivity)
      _ = 4*C*A*(D.radius n/‖S.P (n+1) a‖) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)

assert_kernel_only comparable
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
