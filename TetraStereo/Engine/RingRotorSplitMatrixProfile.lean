import TetraStereo.Engine.RingRotorSplitMatrixTails

/-! # The scaled test law gives uniform variance bounds -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {C : ℝ}

variable {κ : ℝ} {Z : ℕ → Ω → ℝ} {b a : ℕ → ℝ} {B D G : ℝ → ℝ} {c : ℝ}


def Limit (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (b : ℕ → ℝ) (F : ℝ → ℝ) (c : ℝ) :=
  Tendsto (fun n => (∫ u, F (Z n u) ∂μ) / b n) atTop (𝓝 c)

structure Tests (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (b : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 < b n
  meas : ∀ n, Measurable (Z n)
  indep : iIndepFun Z μ
  limits : ∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F → ∃ c, Limit μ Z b F c

def test (a : ℕ → ℝ) (F : ℝ → ℝ) (Z : ℕ → Ω → ℝ) := fun n u => a n * F (Z n u)
def mass (a b : ℕ → ℝ) := fun n => a n ^ 2 * b n

variable (T : Tests μ Z b)
include T

lemma Tests.square (hf : Continuous B) (hs : HasCompactSupport B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, variance (fun u => B (Z n u)) μ ≤ K*b n := by
  obtain ⟨c,ht⟩ := T.limits (B * B) (hf.mul hf) hs.mul_right
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ht)
  refine ⟨|K|,abs_nonneg _,fun n => ?_⟩
  have he := hK _ (Set.mem_range_self n)
  have hu := (le_abs_self _).trans (he.trans (le_abs_self _))
  have hv := (div_le_iff₀ (T.positive n)).mp hu
  have hm : AEStronglyMeasurable (fun u => B (Z n u)) μ := (hf.measurable.comp (T.meas n)).aestronglyMeasurable
  refine (variance_le_expectation_sq hm).trans ?_
  simpa only [Pi.mul_apply,Pi.pow_apply,sq] using hv

theorem Tests.bound (hf : Continuous B) (hs : HasCompactSupport B)
    {v : ℕ → ℝ} (hv : ∀ n, |v n| ≤ |a n|) :
    ∃ K : ℝ, Bounds μ (test v B Z) (mass a b) K := by
  obtain ⟨K,hK,h⟩ := T.square hf hs
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp (hs.isCompact_range hf).isBounded
  refine ⟨K,fun n => ?_,T.indep.comp (fun n u => v n * B u)
    (fun n => measurable_const.mul hf.measurable),fun n => ?_⟩
  · have he : MemLp (fun u => B (Z n u)) 2 μ :=
      MemLp.of_bound (hf.measurable.comp (T.meas n)).aestronglyMeasurable M
        (Eventually.of_forall fun _ => hM _ (Set.mem_range_self _))
    exact he.const_mul _
  · have he := pow_le_pow_left₀ (abs_nonneg _) (hv n) 2
    rw [sq_abs,sq_abs] at he
    unfold test mass
    rw [variance_const_mul]
    exact (mul_le_mul he (h n) (variance_nonneg _ _) (sq_nonneg _)).trans_eq (by ring)

assert_kernel_only Tests.bound
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
