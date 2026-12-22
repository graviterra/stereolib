import TetraStereo.Engine.RingRotorSplitDepthNewMiss
import TetraStereo.Engine.RingRotorSplitDepthNewUpper

/-! # Sharp mean lower bound in the calibrated experiment -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

open Mirror
variable {β : ℝ} {W : ℝ → Ω → ℕ}

def listRatio (X : ℕ → Ω → ℝ) (ω : Ω) := ratios (fun i => X i ω)

def score (X : ℕ → Ω → ℝ) (a L : ℝ) (n : ℕ) (ω : Ω) :=
  value a (exp (-(2*L))) (listRatio X ω) n

def target (X : ℕ → Ω → ℝ) (a L : ℝ) (ω : Ω) :=
  total a (exp (-(2*L))) (listRatio X ω)

def fraction (X : ℕ → Ω → ℝ) (a L : ℝ) (n : ℕ) (ω : Ω) :=
  certificate a (exp (-(2*L))) (listRatio X ω) n

def calibrated (X : ℕ → Ω → ℝ) (a L : ℝ) (ω : Ω) :=
  Launch.symmetric a (exp (-(2*L))) (listRatio X ω)

def failure (X : ℕ → Ω → ℝ) (a β : ℝ) (W : ℝ → Ω → ℕ) (L : ℝ) :=
  {ω | score X a L (W L ω) ω < β * target X a L ω}

def cap (a K : ℝ) := 1 + weight a (exp K)

theorem cap_ge (ha : 0 ≤ a) (K : ℝ) : 1 ≤ cap a K := by
  unfold cap weight
  exact le_add_of_nonneg_right (by positivity)

theorem weight_cap (ha : 0 ≤ a) {u : ℝ} (hu : u ≤ K) : weight a (exp u) ≤ cap a K := by
  unfold cap weight
  have hh := exp_le_exp.mpr hu
  have hp := pow_le_pow_left₀ (exp_pos _).le hh 2
  nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+a^2 by positivity),
    mul_le_mul_of_nonneg_left hh ha]

theorem Online.noise (H : Online μ ℱ X K v) (ha : 0 ≤ a) :
    NoiseBound μ (calibrated X a) (cap a K) := by
  apply Eventually.of_forall
  intro L
  filter_upwards [H.toClock.ae_bound] with ω hw
  refine ⟨fun i => epos ha (exp_pos _) (exp_pos _),?_⟩
  intro i
  rw [mul_comm (cap a K)]
  exact mul_le_mul_of_nonneg_left (weight_cap ha (abs_le.mp (hw i)).2) (exp_pos _).le

omit [MeasurableSpace Ω] in
theorem miss_eq (X : ℕ → Ω → ℝ) (a β : ℝ) (W : ℝ → Ω → ℕ) (L : ℝ) :
    miss X (calibrated X a) a β W L = failure X a β W L := by
  ext ω
  simp only [miss,failure,prefixJ,fullJ,calibrated,listRatio,score,target,total,
    Launch.symmetric_prefix]

variable [IsProbabilityMeasure μ]

theorem Online.reliable_truncated (H : Online μ ℱ X K v) (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 < β) (hw : ∀ L, Rule ℱ (W L))
    (he : Tendsto (fun L => μ.real (failure X a β W L)) atTop (𝓝 0))
    {b : ℝ} (hb' : b < 1/2) : ∀ᶠ L in atTop, b < units μ v W L := by
  apply H.reliable_molecular ha ha'.le (cap_ge ha K) hb (H.noise ha) hw _ hb'
  simp_rw [miss_eq]
  exact he

def mean (μ : Measure Ω) (v : ℝ) (W : ℝ → Ω → ℕ) (L : ℝ) :=
  v * (∫ ω, (W L ω : ℝ) ∂μ) / L^2

theorem Online.reliable_mean (H : Online μ ℱ X K v) (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 < β) (hw : ∀ L, Rule ℱ (W L))
    (he : Tendsto (fun L => μ.real (failure X a β W L)) atTop (𝓝 0))
    {b : ℝ} (hb' : b < 1/2) :
    ∀ᶠ L in atTop, Integrable (fun ω => (W L ω : ℝ)) μ → b < mean μ v W L := by
  filter_upwards [H.reliable_truncated ha ha' hb hw he hb'] with L hL hi
  refine hL.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (integral_mono ((hw L).outlay_int _) hi ?_)
      H.nondegenerate.le) (sq_nonneg L))
  exact fun ω => Nat.cast_le.mpr (min_le_left (W L ω) _)

assert_kernel_only Online.reliable_mean
assert_kernel_only Online.reliable_truncated
end TetraStereo.Engine.RingSaddle.Depth
