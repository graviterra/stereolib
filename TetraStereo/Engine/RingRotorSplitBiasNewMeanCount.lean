import TetraStereo.Engine.RingRotorSplitBiasNewCountLimit

/-! # The mean counting measure of drifted switching ranges -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

open GridWeight

theorem Process.occupied_int (P : Process μ ℱ B) (x : ℝ) (hc : 0 < c) (hd : c < d) :
    Integrable (occupied c d) (P.law x) :=
  (integrable_const _).indicator (P.canonical.history_sub _ _ (P.vacant_meas hc hd)).compl

theorem Process.mesh_int (P : Process μ ℱ B) (x : ℝ) (hc : 0 < c) (hd : c < d) (n : ℕ) :
    Integrable (occupiedMesh c d n) (P.law x) :=
  integrable_finset_sum _ fun j _ => P.occupied_int x
    (grid_point_pos hc hd n j) (grid_lt hd n j)

theorem Process.mesh_mean (P : Process μ ℱ B) (hx : 0 < x)
    (hc : 0 < c) (hd : c < d) (n : ℕ) :
    (∫ ω, occupiedMesh c d n ω ∂P.law x) = expectedMesh x c d n := by
  unfold occupiedMesh expectedMesh
  rw [integral_finset_sum _ (fun j _ => P.occupied_int x
    (grid_point_pos hc hd n j) (grid_lt hd n j))]
  apply Finset.sum_congr rfl
  intro j _
  have hu := grid_point_pos hc hd n j
  have hv := grid_lt hd n j
  exact (integral_indicator_one (P.canonical.history_sub _ _ (P.vacant_meas hu hv)).compl).trans
    (P.occupancy hx hu hv)

theorem Process.mean_turns (P : Process μ ℱ B) (hx : 0 < x) (hc : 0 < c) (hd : c < d) :
    Integrable (actualTurns c d) (P.law x) ∧
      (∫ ω, actualTurns c d ω ∂P.law x) = ∫ r in c..d, turnIntensity x r := by
  have hm : Measurable (actualTurns c d) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      ((P.canonical.sign_chain.count_meas hc hd).mono (P.canonical.history_sub d) le_rfl)
  have hn (n : ℕ) (ω : BrownianPath) : 0 ≤ occupiedMesh c d n ω :=
    Finset.sum_nonneg fun _ _ => occupied_nonneg ..
  have hu : ∀ᵐ ω ∂P.law x, 0 ≤ actualTurns c d ω :=
    ae_of_all _ fun _ => Nat.cast_nonneg _
  have hl : ∀ᵐ ω ∂P.law x, Tendsto (fun n => occupiedMesh c d n ω)
      atTop (𝓝 (actualTurns c d ω)) := by
    filter_upwards [P.drift_path x] with ω hw
    exact tendsto_const_nhds.congr' ((occupied_exact hw hc hd).mono fun _ h => h.symm)
  have he : Tendsto (fun n => ∫ ω, occupiedMesh c d n ω ∂P.law x) atTop
      (𝓝 (∫ r in c..d, turnIntensity x r)) :=
    (expectedMesh_limit hx hc hd).congr' (Eventually.of_forall fun n => (P.mesh_mean hx hc hd n).symm)
  have hi := integrable_limit hm.aemeasurable hu (P.mesh_int x hc hd) hn hl he
  refine ⟨hi,tendsto_nhds_unique ?_ he⟩
  apply tendsto_integral_of_dominated_convergence _ (fun n => (P.mesh_int x hc hd n).1) hi _ hl
  intro n
  filter_upwards [P.drift_path x] with ω hw
  rw [Real.norm_of_nonneg (hn _ _)]
  exact occupied_upper hw hc hd n

theorem Process.turn_intensity (P : Process μ ℱ B) (hx : 0 < x) (hc : 0 < c) (hd : c < d) :
    (∫ ω, ((Extrema.turns (track atTime ω) c d).ncard : ℝ) ∂P.law x) =
      ∫ r in c..d, x^2 * r / sinh (x*r)^2 := by
  have h := (P.mean_turns hx hc hd).2
  simp_rw [turnIntensity_eq] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [P.drift_path x] with ω hw
  exact (actualTurns_eq hw hc hd).symm

assert_kernel_only Process.mean_turns
assert_kernel_only Process.turn_intensity
end TetraStereo.Engine.RingSaddle.Wiener
