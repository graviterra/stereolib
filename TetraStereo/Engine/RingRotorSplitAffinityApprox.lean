import TetraStereo.Engine.RingRotorSplitAffinityFinite

/-! # A uniform comparison of cylinder events using the unsampled deficit -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Affinity

variable {X : Type*} [MeasurableSpace X]
variable {p q : ℕ → Measure X} {u : ℕ → X → ℝ}
    [∀ i, IsProbabilityMeasure (p i)] [∀ i, IsProbabilityMeasure (q i)]


theorem deficit {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (I : Finset ℕ) :
    1 - ∏ i ∈ I, a i ≤ ∑ i ∈ I, (1 - a i) := by
  induction I using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hl := prod_le_one (s := s) (f := a) (fun i _ => (ha i).1) (fun i _ => (ha i).2)
    nlinarith [mul_nonneg (sub_nonneg.mpr (ha i).2) (sub_nonneg.mpr hl)]

theorem compare {μ : Measure X} {r s : X → ℝ}
    (hr : Integrable (fun x => r x ^ 2) μ) (hs : Integrable (fun x => s x ^ 2) μ)
    (ht : Integrable (fun x => r x * s x) μ)
    (h₁ : (∫ x, r x ^ 2 ∂μ) = 1) (h₂ : (∫ x, s x ^ 2 ∂μ) = 1) (A : Set X) :
    (∫ x in A, r x ^ 2 ∂μ) ≤
      2*(∫ x in A, s x ^ 2 ∂μ) + 4*(1 - ∫ x, r x*s x ∂μ) := by
  let F (x : X) := (r x)^2 + (s x)^2 - 2*(r x*s x)
  have hf : Integrable F μ := (hr.add hs).sub (ht.const_mul _)
  have hl : (∫ x in A, F x ∂μ) ≤ 2*(1 - ∫ x, r x*s x ∂μ) := by
    apply (setIntegral_le_integral hf (Eventually.of_forall (fun x => show 0 ≤ F x by
      unfold F; nlinarith [sq_nonneg (r x - s x)]))).trans
    unfold F
    have hh : Integrable (fun x => (r x)^2 + (s x)^2) μ := hr.add hs
    rw [integral_sub hh (ht.const_mul 2),integral_add hr hs,
      integral_const_mul,h₁,h₂]
    exact le_of_eq (by ring)
  have hh : (∫ x in A, r x ^ 2 ∂μ) ≤ ∫ x in A, 2*(s x)^2 + 2*F x ∂μ :=
    integral_mono hr.integrableOn ((hs.const_mul 2).integrableOn.add
      (hf.const_mul 2).integrableOn) (fun x => by
        change (r x)^2 ≤ 2*(s x)^2 + 2*F x
        unfold F
        nlinarith [sq_nonneg (r x - 2*s x)])
  rw [integral_add (hs.const_mul 2).integrableOn (hf.const_mul 2).integrableOn,
    integral_const_mul,integral_const_mul] at hh
  linarith

variable (h : ∀ i, Tilt (p i) (q i) (u i))
include h

theorem approx (I J : Finset ℕ) (hj : J ⊆ I) (A : Set (I → X)) (ha : MeasurableSet A) :
    (Measure.infinitePi q).real (I.restrict ⁻¹' A) ≤
    2*(∫ x in I.restrict ⁻¹' A, (root u J x)^2 ∂Measure.infinitePi p)
      + 4*∑ i ∈ I \ J, loss p u i := by
  rw [marginal h I A ha]
  have hm := mixed h I J hj
  refine (compare (square h I).1 (square h J).1 hm.1 (square h I).2 (square h J).2 _).trans ?_
  rw [hm.2]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [loss,sub_sub_cancel] using deficit (fun i => (h i).bounds) (I \ J)

assert_kernel_only deficit
assert_kernel_only compare
assert_kernel_only approx
end TetraStereo.Engine.RingSaddle.Affinity
