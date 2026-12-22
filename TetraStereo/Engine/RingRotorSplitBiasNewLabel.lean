import TetraStereo.Engine.RingRotorSplitResolutionDeficiency
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.ConditionalProbability

/-! # A finite measurable quantizer for the positive drift likelihoods -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
variable [IsProbabilityMeasure μ] {δ ε : ℝ}

abbrev Bin (ε : ℝ) := Fin (⌊2/ε⌋₊ + 1)
def bin (ε x : ℝ) : Bin ε :=
  ⟨min ⌊x/ε⌋₊ ⌊2/ε⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩

def left (ε : ℝ) (k : Bin ε) : ℝ := k.val*ε

theorem bin_meas (ε : ℝ) : Measurable (bin ε) := by
  let q : ℕ → Bin ε := fun j => ⟨min j ⌊2/ε⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩
  exact (measurable_of_countable q).comp (measurable_id.div_const ε).nat_floor

theorem bin_close (he : 0 < ε) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) :
    left ε (bin ε x) ≤ x ∧ x ≤ left ε (bin ε x)+ε := by
  have hm := Nat.floor_mono (div_le_div_of_nonneg_right hx.2 he.le)
  unfold left bin
  dsimp only
  rw [min_eq_left hm]
  have h₁ := (le_div_iff₀ he).mp (Nat.floor_le (div_nonneg hx.1 he.le))
  have h₂ := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one (x/ε))
  exact ⟨h₁,by linarith⟩

def grid (ε : ℝ) (k : Bin ε) := min 2 (1+left ε k)

theorem grid_mem (he : 0 < ε) (k : Bin ε) : grid ε k ∈ Icc (1:ℝ) 2 :=
  ⟨le_min (by norm_num) (le_add_of_nonneg_right (by unfold left; positivity)),min_le_left _ _⟩

theorem grid_close (he : 0 < ε) (hδ : δ ∈ Icc (1:ℝ) 2) :
    ∃ k, grid ε k ≤ δ ∧ δ ≤ grid ε k + ε := by
  obtain ⟨h₁,h₂⟩ := bin_close he (x := δ-1) ⟨by linarith [hδ.1],by linarith [hδ.2]⟩
  refine ⟨bin ε (δ-1),?_⟩
  rw [grid,min_eq_right (by linarith [hδ.2])]
  constructor <;> linarith

def weight (P : Process μ ℱ B) (δ : ℝ) (a : RangeData) :=
  ((P.curveLaw δ).rnDeriv (P.curveLaw 1) a).toReal

theorem weight_le (P : Process μ ℱ B) (hδ : δ ∈ Icc (1:ℝ) 2) :
    ∀ᵐ a ∂P.curveLaw 1, weight P δ a ≤ 2 := by
  refine ae_le_of_forall_setIntegral_le (f := weight P δ) (g := fun _ => 2)
    Measure.integrable_toReal_rnDeriv (integrable_const _) ?_
  intro s hs _
  unfold weight
  rw [Measure.setIntegral_toReal_rnDeriv (P.curve_ac one_pos (one_pos.trans_le hδ.1)),
    setIntegral_const,smul_eq_mul]
  nlinarith [P.upper_bound one_pos hδ.1 hs,
    mul_le_mul_of_nonneg_left hδ.2 (measureReal_nonneg (μ := P.curveLaw 1) (s := s))]

abbrev Tag (ε : ℝ) := Bin ε → Bin ε
def mark (P : Process μ ℱ B) (ε : ℝ) (a : RangeData) : Tag ε :=
  fun k => bin ε (weight P (grid ε k) a)

omit [IsProbabilityMeasure μ] in
theorem mark_meas (P : Process μ ℱ B) (ε : ℝ) : Measurable (mark P ε) :=
  measurable_pi_lambda _ fun _ => (bin_meas ε).comp
    (Measure.measurable_rnDeriv _ _).ennreal_toReal

assert_kernel_only grid_close
assert_kernel_only weight_le
assert_kernel_only mark_meas
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
