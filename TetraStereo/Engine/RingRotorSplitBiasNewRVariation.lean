import TetraStereo.Engine.RingRotorSplitBiasNewRChord

/-! # A dimension-free path variation bound from the Rice integral -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)

open Mesh

def partition (l r : ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range (n+1), E.gap (node l r n i) (node l r n (i+1)) ω

def price (l r : ℝ) (n : ℕ) (ω : Ω) :=
  ENNReal.ofReal (E.partition l r n ω ^ 2)

def budget (l r : ℝ) (ω : Ω) :=
  liminf (fun n => E.price l r n ω) atTop

theorem price_meas (l r : ℝ) (n : ℕ) : Measurable (E.price l r n) :=
  ((Finset.measurable_fun_sum _ (fun _ _ =>
    ((E.measurable_Z _).sub (E.measurable_Z _)).abs)).pow_const 2).ennreal_ofReal

theorem budget_meas (l r : ℝ) : Measurable (E.budget l r) :=
  Measurable.liminf (E.price_meas l r)

theorem price_bound [IsProbabilityMeasure μ] (l r : ℝ) (n : ℕ) :
    (∫⁻ ω, E.price l r n ω ∂μ) ≤ ENNReal.ofReal ((π * E.mesh_prob l r n)^2) := by
  let f := fun i => E.gap (node l r n i) (node l r n (i+1))
  have h (i) : MemLp (f i) 2 μ := E.gap_lp _ _
  have hi : Integrable (fun ω => E.partition l r n ω ^ 2) μ :=
    (memLp_finset_sum (Finset.range (n+1)) (fun i _ => h i)).integrable_sq
  unfold price
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply (sum_vector h (n+1)).trans
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [mesh_prob,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => E.gap_angle _ _

theorem budget_bound [IsProbabilityMeasure μ] (hl : l < r) :
    (∫⁻ ω, E.budget l r ω ∂μ) ≤ ENNReal.ofReal ((π * E.primitive l r)^2) := by
  have ht := ENNReal.tendsto_ofReal (((E.mesh_limit hl).const_mul π).pow 2)
  refine (lintegral_liminf_le (E.price_meas l r)).trans ?_
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall (E.price_bound l r))

assert_kernel_only budget_bound
assert_kernel_only budget_meas
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
