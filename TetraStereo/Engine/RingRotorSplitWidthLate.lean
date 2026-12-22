import TetraStereo.Engine.RingRotorSplitWidthPhysical

/-! # Weak convergence is insensitive to finitely many short horizons -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open Split Split.Storage

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ℕ → Ω → C(Interval,ℝ)} {Y : Ω' → C(Interval,ℝ)}
    {a b v : ℝ}

local instance : MeasurableSpace C(Interval,ℝ) := borel _
local instance : BorelSpace C(Interval,ℝ) := ⟨rfl⟩

/-- Padding the finite prefix allows the all-horizon comparison to be used
even when a collection of early storage radii vanishes identically. -/
theorem eventual_joint {F G : (n : ℕ) → Ω → Fin (n+1) → ℝ}
    (hv : 0 < v) (hF : ∀ n i, Measurable fun ω => F n ω i)
    (hG : ∀ n i, Measurable fun ω => G n ω i)
    (hm : ∀ n, Measurable (X n)) (hy : AEMeasurable Y ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(Interval,ℝ))
      (fun n => ⟨μ.map (X n), Measure.isProbabilityMeasure_map (hm n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map Y, Measure.isProbabilityMeasure_map hy⟩))
    (ha : 0 ≤ a) (hb : 0 ≤ b) {M : ℕ}
    (h : ∀ n, M ≤ n+1 → ∀ᵐ ω ∂μ,
      Panel n (F n ω) (2*level v n) (budget a b n) (peak (X n ω)) ∧
      Panel n (G n ω) (level v n) (budget a b n) (peak (-X n ω))) :
    Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun n => ⟨μ.map (pair v F G n),
        Measure.isProbabilityMeasure_map (pair_meas hF hG v n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (extreme ∘ Y),
        Measure.isProbabilityMeasure_map (extreme_meas.comp_aemeasurable hy)⟩) := by

  let U (n : ℕ) (ω : Ω) (i : Fin (n+1)) :=
    if M ≤ n+1 then F n ω i else exp (2*level v n*peak (X n ω))
  let V (n : ℕ) (ω : Ω) (i : Fin (n+1)) :=
    if M ≤ n+1 then G n ω i else exp (level v n*peak (-X n ω))
  have hu (n) (i : Fin (n+1)) : Measurable fun ω => U n ω i := by
    unfold U
    split
    · exact hF n i
    · exact (measurable_const.mul (peak_cont.measurable.comp (hm n))).exp
  have hv' (n) (i : Fin (n+1)) : Measurable fun ω => V n ω i := by
    unfold V
    split
    · exact hG n i
    · exact (measurable_const.mul (peak_cont.measurable.comp (hm n).neg)).exp
  have hp n : ∀ᵐ ω ∂μ,
      Panel n (U n ω) (2*level v n) (budget a b n) (peak (X n ω)) ∧
      Panel n (V n ω) (level v n) (budget a b n) (peak (-X n ω)) := by
    by_cases hn : M ≤ n+1
    · simpa [U,V,hn] using h n hn
    have he : 0 ≤ budget a b n := add_nonneg ha (mul_nonneg hb (log_nonneg (by simp)))
    have hh (s y : ℝ) : Panel n (fun _ => exp (s*y)) s (budget a b n) y :=
      ⟨fun _ => ⟨(exp_pos _).le,exp_le_exp.mpr (le_add_of_nonneg_right he)⟩,
        0,exp_le_exp.mpr (sub_le_self _ he)⟩
    filter_upwards with ω
    simp only [U,V,if_neg hn]
    exact ⟨hh _ _,hh _ _⟩
  apply (joint hv hu hv' (fun n => (hm n).aemeasurable) hy hLaw hp).congr'
  filter_upwards [eventually_ge_atTop M] with n hn
  have he : M ≤ n+1 := by omega
  exact Subtype.ext (congrArg (Measure.map · μ) (show pair v U V n = pair v F G n by
    funext ω
    simp [pair,U,V,he]))

assert_kernel_only eventual_joint

end TetraStereo.Engine.RingSaddle.Width
