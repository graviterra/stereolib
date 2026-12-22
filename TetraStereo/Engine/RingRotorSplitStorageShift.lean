import TetraStereo.Engine.RingRotorSplitStorageSensor

/-! # Bounded reporting errors at finite weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {X : Type*} [MeasurableSpace X]

lemma upper {μ : Measure X} {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : μ.map f ≪ μ.map g) {r : ℝ} (hg' : ∀ᵐ x ∂μ, g x ≤ r) :
    ∀ᵐ x ∂μ, f x ≤ r := by
  have hh : ∀ᵐ y ∂μ.map g, y ≤ r :=
    (ae_map_iff hg.aemeasurable (measurableSet_le measurable_id measurable_const)).mpr hg'
  exact ae_of_ae_map (p := (· ≤ r)) hf.aemeasurable (hh.filter_mono h.ae_le)

/-- If both corrections have arbitrarily precise finite approximations with
the same null sets, one-sided domination precludes a positive translation. -/
theorem no_shift (μ : Measure X) [IsProbabilityMeasure μ] {F G U V : X → ℝ}
    (hF : Measurable F) (hG : Measurable G) (hU : Measurable U) (hV : Measurable V)
    (hf : μ.map F ≪ μ.map G) (hv : μ.map V ≪ μ.map U)
    {M a b ε : ℝ} (hm : ∀ᵐ x ∂μ, |V x| ≤ M)
    (ha : ∀ᵐ x ∂μ, a + U x - ε ≤ F x)
    (hb : ∀ᵐ x ∂μ, G x ≤ b + V x + ε) : a - b ≤ 2*ε := by
  by_contra! h
  let d := a - b - 2*ε
  have hd : 0 < d := sub_pos.mpr h
  have hstep (n : ℕ) : ∀ᵐ x ∂μ, V x ≤ M - n*d := by
    induction n with
    | zero => simpa using hm.mono (fun x hx => (le_abs_self _).trans hx)
    | succ n ih =>
      have hh : ∀ᵐ x ∂μ, G x ≤ b + (M - n*d) + ε := by
        filter_upwards [hb,ih] with x hx hy
        linarith
      apply upper hV hU hv
      filter_upwards [ha,upper hF hG hf hh] with x hx hy
      rw [Nat.cast_succ]
      unfold d at *
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*M / d)
  obtain ⟨x,hx,hy⟩ := (hm.and (hstep n)).exists
  linarith only [(abs_le.mp hx).1,hy,(div_lt_iff₀ hd).mp hn]

variable {ι : Type*} [Fintype ι] {S : Schedule ι}

namespace Budget
variable (B : Budget S)

def allowance (n : ℕ) := B.C * B.radius n

lemma finite_cost : Summable B.allowance := B.finite.mul_left B.C

lemma tail {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ q r, B.Fits q r →
      ‖(∑' j, correction S q r j) - ∑ j ∈ range n, correction S q r j‖ ≤ ε := by
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp B.finite_cost.hasSum.tendsto_sum_nat ε hε).exists
  refine ⟨n,fun q r h => ?_⟩
  rw [dist_comm,Real.dist_eq,← B.finite_cost.sum_add_tsum_nat_add n,add_sub_cancel_left] at hn
  rw [← (B.series h).sum_add_tsum_nat_add n,add_sub_cancel_left]
  have hs := (summable_nat_add_iff n).mpr B.finite_cost
  have hi : ∀ j, ‖correction S q r (j+n)‖ ≤ B.allowance (j+n) := fun _ => B.bound h _
  have ht := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hi hs
  exact (norm_tsum_le_tsum_norm ht).trans
    ((ht.tsum_le_tsum hi hs).trans ((le_abs_self _).trans hn.le))

assert_kernel_only tail
end Budget
assert_kernel_only no_shift
end TetraStereo.Engine.RingSaddle.Split.Storage
