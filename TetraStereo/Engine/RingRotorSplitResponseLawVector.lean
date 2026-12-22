import TetraStereo.Engine.RingRotorSplitResponseLawGains
import TetraStereo.Engine.RingRotorSplitResponseJoint
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Joint weak convergence of height, slope and gain at finite sets of levels

The derivative is measurable in the clock by secants, also for the
infinite record. The coupling is an explicit input.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {c d : ℝ} [IsProbabilityMeasure μ]
open Response.Clock
variable {X : ℕ → Ω → ℕ → ℝ} {L : ℕ → ℝ} {N : ℕ → Option ℕ} {v a k y : ℝ}

theorem marginal_meas {x : Ω → ℕ → ℝ} {s : ℝ} {n : Option ℕ}
    (ha : 0 ≤ a) (hn : Covers 1 n) (hm : ∀ i, Measurable (fun ω => x ω i)) :
    Measurable (fun ω => SplitExit.marginal a s (x ω) n) := by
  let F := fun (ω : Ω) (z : ℝ) => log (SplitExit.record a z (x ω) n) / 2
  have hd (ω) : HasDerivAt (F ω) (SplitExit.marginal a s (x ω) n) s := by
    unfold F
    rw [marginal_eq ha hn]
    simp_rw [← as_record]
    exact (read_shape _ _ _).log_deriv _ (positive ha
      (show SplitExit.walk (x ω) 0 = 0 by simp [SplitExit.walk,SplitExit.word]) hn (exp_pos _))
  let r := fun j : ℕ => s + 1/((j:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 s) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
  have ht : Tendsto r atTop (𝓝[≠] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall fun j =>
      (show s < r j from lt_add_of_pos_right _ (by positivity)).ne'⟩
  apply measurable_of_tendsto_metrizable (f := fun j ω => slope (F ω) s (r j))
  · intro j
    have h (z) : Measurable (fun ω => F ω z) :=
      (SplitExit.record_measurable hm a z n).log.div_const _
    simp_rw [slope_def_field]
    exact ((h (r j)).sub (h s)).div_const _
  exact tendsto_pi_nhds.mpr fun ω => (hd ω).tendsto_slope.comp ht

variable {ι : Type*}

def responseVector (C K : ι → ℝ) (a L : ℝ) (n : Option ℕ) (x : ℕ → ℝ)
    (i : ι) : ℝ × ℝ × ℝ :=
  (log (SplitExit.record a (C i * L) x n) / 2 / L,
   SplitExit.marginal a (C i * L) x n,
   SplitExit.record a (C i * L + log (K i)) x n / SplitExit.record a (C i * L) x n)

def limitVector (C K : ι → ℝ) (f : ℝ → ℝ) (i : ι) : ℝ × ℝ × ℝ :=
  (Extrema.high f (C i),Extrema.mark f (C i),1 + ((K i)^2-1) * Extrema.mark f (C i))

theorem responseVector_meas {x : Ω → ℕ → ℝ} {n : Option ℕ} (C K : ι → ℝ) (L : ℝ)
    (ha : 0 ≤ a) (hn : Covers 1 n) (hm : ∀ i, Measurable (fun ω => x ω i)) :
    Measurable (fun ω => responseVector C K a L n (x ω)) := by
  apply measurable_pi_lambda
  intro i
  have hr := SplitExit.record_measurable hm a (C i * L) n
  exact ((hr.log.div_const _).div_const _).prodMk
    ((marginal_meas ha hn hm).prodMk ((SplitExit.record_measurable hm _ _ _).div hr))

omit [IsProbabilityMeasure μ] in
theorem Process.limitVector_meas (H : Process μ ℱ B) (C K : ι → ℝ) :
    Measurable (fun ω => limitVector C K (track B ω)) := by
  apply measurable_pi_lambda
  intro i
  have hm := H.mark_meas (C i)
  exact (H.high_meas (C i)).prodMk (hm.prodMk
    (measurable_const.add (measurable_const.mul hm)))

theorem Process.vector_ae [Countable ι] (H : Process μ ℱ B)
    (ha : 0 ≤ a) (hn : Long N L v) (hp : ∀ n, Covers 1 (N n))
    (hx : ∀ᵐ ω ∂μ, Tracks (track B ω) (fun n => SplitExit.walk (X n ω)) L v)
    (C K : ι → ℝ) (hc : ∀ i, 0 < C i) (hk : ∀ i, 0 < K i) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => responseVector C K a (L n) (N n) (X n ω))
      atTop (𝓝 (limitVector C K (track B ω))) := by
  filter_upwards [H.joint_response ha hn hp hx C hc] with ω hw
  apply tendsto_pi_nhds.mpr
  intro i
  have hl := (hw.1 _ _ (hc i) le_rfl).1.tendsto_at (left_mem_Icc.mpr le_rfl)
  exact hl.prodMk_nhds ((hw.2 i).1.prodMk_nhds ((hw.2 i).2 _ (hk i)))

theorem Process.vector_law [Fintype ι] (H : Process μ ℱ B)
    (ha : 0 ≤ a) (hn : Long N L v) (hp : ∀ n, Covers 1 (N n))
    (hx : ∀ᵐ ω ∂μ, Tracks (track B ω) (fun n => SplitExit.walk (X n ω)) L v)
    (hm : ∀ n i, Measurable (fun ω => X n ω i))
    (C K : ι → ℝ) (hc : ∀ i, 0 < C i) (hk : ∀ i, 0 < K i) :
    TendstoInDistribution (fun n ω => responseVector C K a (L n) (N n) (X n ω))
      atTop (fun ω => limitVector C K (track B ω)) μ := by
  have hg n := responseVector_meas C K (L n) ha (hp n) (hm n)
  exact (tendstoInMeasure_of_tendsto_ae (fun n => (hg n).aestronglyMeasurable)
    (H.vector_ae ha hn hp hx C K hc hk)).tendstoInDistribution (fun n => (hg n).aemeasurable)

assert_kernel_only marginal_meas
assert_kernel_only responseVector_meas
assert_kernel_only Process.limitVector_meas
assert_kernel_only Process.vector_law
end TetraStereo.Engine.RingSaddle.Wiener
