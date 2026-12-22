import TetraStereo.Engine.RingRotorSplitDirectionHeavy
import TetraStereo.Engine.RingRotorSplitMatrixBlocks

/-! # Convergent normalized rows that retain infinite observation cost -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Directions

open Power MatrixLaunch.Model.Robust

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem along {w : ℕ → ℝ} {z : ℕ → E} (hp : ∀ i, 0 ≤ w i)
    (hz : ∀ i, 0 < w i → ‖z i‖ = 1) (hd : ¬ Summable w) :
    ∃ a : E, ‖a‖ = 1 ∧ ∃ j : ℕ → ℕ, StrictMono j ∧
      ¬ Summable (w ∘ j) ∧ Tendsto (z ∘ j) atTop (𝓝 a) := by
  haveI := FiniteDimensional.proper_real E
  obtain ⟨a,ha,hg⟩ := heavy (isCompact_sphere (0 : E) 1) hp
    (fun i hi => by simpa [Metric.mem_sphere] using hz i hi) hd
  let p := fun m : ℕ => z ⁻¹' Metric.ball a (1/((m:ℝ)+1))
  have hm : Antitone p := by
    intro m n h
    exact Set.preimage_mono (Metric.ball_subset_ball (one_div_le_one_div_of_le
      (by positivity) (by gcongr)))
  obtain ⟨j,hj,hw,he⟩ := subsequence hp p hm (fun m => hg _ (by positivity))
  refine ⟨a,by simpa [Metric.mem_sphere] using ha,j,hj,hw,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨m,hm'⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)).exists
  filter_upwards [he m] with i hi
  exact lt_trans (Metric.mem_ball.mp hi) hm'

theorem direction {s : ℕ → ℝ} {κ : ℝ} (hs : ∀ i, 0 ≤ s i) (hk : 0 ≤ κ) (hu : κ ≤ 2)
    (b : ℕ → E →L[ℝ] ℝ) (v : E) (hd : ¬ Summable (fun n => cost κ (s n) (b n v))) :
    ∃ a : E →L[ℝ] ℝ, a ≠ 0 ∧ ∃ j : ℕ → ℕ, StrictMono j ∧
      ¬ Summable (fun n => cost κ (s (j n)) ‖b (j n)‖) ∧
      ∀ x, Tendsto (fun n => b (j n) x / ‖b (j n)‖) atTop (𝓝 (a x)) := by
  let z := fun i => ‖b i‖⁻¹ • b i
  let w := fun i => cost κ (s i) ‖b i‖
  have hw : ¬ Summable w := by
    intro h
    apply hd
    refine Summable.of_nonneg_of_le (fun n => cost_nonneg (hs n) κ _) ?_
      (h.mul_left ((max 1 |‖v‖|)^2))
    intro i
    refine (cost_mono hk hu (hs i) ?_).trans (scalar_bound hk hu (hs i) ‖v‖ ‖b i‖)
    rw [mul_comm,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (b i).le_opNorm v
  have hz (i) (hi : 0 < w i) : ‖z i‖ = 1 := by
    have hn : ‖b i‖ ≠ 0 := by
      intro h
      simp [w,h,cost] at hi
    simp [z,norm_smul,hn]
  obtain ⟨a,ha,j,hj,hw',ht⟩ := along (fun i => cost_nonneg (hs i) κ ‖b i‖) hz hw
  refine ⟨a,fun h => by simp [h] at ha,j,hj,hw',fun x => ?_⟩
  have he : Continuous (fun L : E →L[ℝ] ℝ => L x) := by fun_prop
  simpa only [z,Function.comp_def,ContinuousLinearMap.smul_apply,smul_eq_mul,
    div_eq_inv_mul] using (he.tendsto a).comp ht

assert_kernel_only along
assert_kernel_only direction
end TetraStereo.Engine.RingSaddle.Directions
