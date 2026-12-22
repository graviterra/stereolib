import TetraStereo.Engine.RingRotorSplitMatrixEmpirical

/-! # A single local test linearizes every vanishing relative error -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {C : ℝ}

variable {κ : ℝ} {Z : ℕ → Ω → ℝ} {b a : ℕ → ℝ} {B D G : ℝ → ℝ} {c : ℝ}


structure Probe (B D G : ℝ → ℝ) : Prop where
  test : Continuous B
  derivative : Continuous D
  envelope : Continuous G
  compact : HasCompactSupport B
  compactD : HasCompactSupport D
  compactG : HasCompactSupport G
  domination : ∀ z, |D z| ≤ G z
  taylor : ∀ z u, |u| ≤ 1 → |B (z+u) - B z - u*D z| ≤ u^2 * G z

variable (P : Probe B D G)
include P

lemma Probe.bound {z y v t r : ℝ} (hy : y = z + v*r) (hv : |v*r| ≤ 1) :
    |v * B y - v * B z - t * (v^2 * D z)| ≤
      (|r-t| + |v| * r^2) * (v^2*G z) := by
  rw [hy,show v * B (z + v*r) - v * B z - t * (v^2 * D z) =
      v * (B (z+v*r) - B z - (v*r)*D z) + (r-t)*v^2*D z by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg v)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (P.taylor z (v*r) hv) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (P.domination z) (by positivity))).trans_eq (by ring)

theorem Probe.remainder {p : ℕ → ℕ} {t g : ℝ} {z y : ℕ → ℝ}
    (ht : Tendsto p atTop atTop) (hw : ∀ n, 0 < w n) (hd : ¬ Summable w)
    (ha : ∀ n, a n ≠ 0) (hs : Tendsto a atTop (𝓝 0))
    (hg : Tendsto (fun n => total (fun j => a j^2 * G (z j)) (p n) / total w (p n))
      atTop (𝓝 g))
    (hy : Tendsto (fun n => (y n-z n) / a n) atTop (𝓝 t)) :
    Tendsto (fun n => total (fun j => a j * B (y j) - a j * B (z j) -
      t * (a j^2 * D (z j))) (p n) / total w (p n)) atTop (𝓝 0) := by
  let r := fun n => (y n-z n) / a n
  let δ := fun n => |r n - t| + |a n| * r n ^ 2
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,r] using (hy.sub_const t).abs.add (hs.abs.mul (hy.pow 2))
  have hv : Tendsto (fun n => |a n * r n|) atTop (𝓝 0) := by
    simpa [r] using (hs.mul hy).abs
  refine negligible hw hd ht (fun j =>
    mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans (P.domination _))) hg
    (fun j => by unfold δ; positivity) hδ ?_
  filter_upwards [hv.eventually (ge_mem_nhds zero_lt_one)] with n hn
  exact P.bound (by unfold r; rw [mul_div_cancel₀ _ (ha n),add_sub_cancel]) hn

assert_kernel_only Probe.remainder
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
