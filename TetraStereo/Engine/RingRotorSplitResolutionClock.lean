import TetraStereo.Engine.RingRotorSplitResolutionSimulate

/-! # The finite binary clock estimate under pairwise independence -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Resolution

abbrev Word (n : ℕ) := Fin n → Bool
variable {n : ℕ} {L δ : ℝ} {ν : Measure (Word n)} [IsProbabilityMeasure ν]

def signAt (i : Fin n) (w : Word n) : ℝ := if w i then 1 else -1

structure ClockLaw (ν : Measure (Word n)) (L δ : ℝ) : Prop where
  mean : ∀ i, (∫ w, signAt i w ∂ν) = δ / L
  indep : Pairwise fun i j => IndepFun (signAt i) (signAt j) ν

def estimate (L : ℝ) (w : Word n) := (L / n) * ∑ i, signAt i w

theorem ClockLaw.error (h : ClockLaw ν L δ) (hL : 0 < L) (hn : 0 < n) :
    (∫ w, (estimate L w - δ)^2 ∂ν) ≤ L^2/n := by
  have hN : (n:ℝ) ≠ 0 := by positivity
  have hs (i : Fin n) : MemLp (signAt i) 2 ν := by
    refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun w => by simp [signAt]; split <;> simp
  have hv (i : Fin n) : variance (signAt i) ν ≤ 1 := by
    have h' : ∀ᵐ w ∂ν, signAt i w ∈ Icc (-1:ℝ) 1 :=
      ae_of_all _ fun w => by unfold signAt; split <;> norm_num
    convert variance_le_sq_of_bounded h' (measurable_of_countable _).aemeasurable using 1
    norm_num
  have ha : (∫ w, estimate L w ∂ν) = δ := by
    unfold estimate
    rw [integral_const_mul,integral_finset_sum _ (fun i _ => (hs i).integrable (by norm_num))]
    simp only [h.mean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hb : variance (∑ i : Fin n, signAt i) ν ≤ n := by
    rw [IndepFun.variance_sum (fun i _ => hs i) (fun i _ j _ hij => h.indep hij)]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i))
  rw [← ha,← variance_eq_integral (measurable_of_countable (estimate (n := n) L)).aemeasurable]
  have he : (estimate L : Word n → ℝ) = fun w => (L / n) * (∑ i : Fin n, signAt i) w := by
    ext w
    simp [estimate,Finset.sum_apply]
  rw [he,variance_const_mul]
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq
  field_simp

assert_kernel_only ClockLaw.error
end TetraStereo.Engine.RingSaddle.Resolution
