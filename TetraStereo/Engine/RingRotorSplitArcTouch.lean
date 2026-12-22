import TetraStereo.Engine.RingRotorSplitArcFinite
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Maps.Proper.Basic

/-! # A Gaussian translate argument excluding one-sided zeros

Every standard finite-dimensional Gaussian law is equivalent to
each translate. A direction with strictly positive inner product at
every observation therefore rules out a zero minimum or maximum,
simultaneously on every rational interval. No nondegeneracy of the
derivative and no a priori bound on the number of zeros is needed.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral
open MeasureTheory ProbabilityTheory Set Filter Launch Launch.FiniteShift
open scoped Function
set_option maxHeartbeats 700000

theorem translate_null {ι : Type} [Fintype ι] (h : ι → ℝ) {A : Set (ι → ℝ)}
    (hA : MeasurableSet A) (hd : Pairwise (Disjoint on fun t => FiniteShift.translate h t ⁻¹' A)) :
    standard ι A = 0 := by
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := standard ι)
    (fun t => FiniteShift.measurable_translate h t hA) hd
  by_contra hin
  refine (Set.not_countable_univ (α := ℝ)) (hc.mono ?_)
  intro t _
  change 0 < standard ι (FiniteShift.translate h t ⁻¹' A)
  refine lt_of_le_of_ne bot_le ?_
  intro hz
  apply hin
  have hab : FiniteShift.law h (-t) ≪ standard ι := by
    rw [(FiniteShift.experiment h).density, law_zero]
    exact withDensity_absolutelyContinuous _ _
  have he := hab hz.symm
  rw [FiniteShift.law, Measure.map_apply (FiniteShift.measurable_translate _ _)
    (measurable_translate _ _ hA), Set.preimage_preimage,
    show (fun x => FiniteShift.translate h t (FiniteShift.translate h (-t) x)) = id by
      funext w i; simp only [FiniteShift.translate, id_eq]; ring,
    Set.preimage_id] at he
  exact he

namespace Experiment

variable {ι : Type} [Fintype ι] (E : Experiment ι)

theorem joint_continuous : Continuous (fun p : ((ι ⊕ ι) → ℝ) × ℝ => E.Z p.2 p.1) := by
  unfold Z FiniteShift.score
  refine continuous_finset_sum _ fun i _ => Continuous.mul ?_ ((continuous_apply i).comp continuous_fst)
  refine Continuous.comp (f := Prod.snd) (g := fun x => E.vector x i) ?_ continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro s
  cases i with
  | inl i => exact (E.velocity_deriv i s).continuousAt
  | inr i => exact (E.displacement_deriv i s).continuousAt

theorem hit_closed (K : Set ℝ) (hK : IsCompact K) :
    IsClosed {w | ∃ x ∈ K, E.Z x w = 0} := by
  letI := isCompact_iff_compactSpace.mp hK
  let A := {p : ((ι ⊕ ι) → ℝ) × K | E.Z p.2 p.1 = 0}
  have hs : Continuous (fun p : ((ι ⊕ ι) → ℝ) × K => (p.1, p.2.val)) := by fun_prop
  have hs' : Continuous (fun p : ((ι ⊕ ι) → ℝ) × K => E.Z p.2 p.1) :=
    E.joint_continuous.comp hs
  have hc : IsClosed A := isClosed_eq hs' continuous_const
  have he : {w | ∃ x ∈ K, E.Z x w = 0} = Prod.fst '' A := by
    ext w
    constructor
    · rintro ⟨x,hx,hh⟩
      exact ⟨(w,⟨x,hx⟩),hh,rfl⟩
    · rintro ⟨⟨w,x⟩,hx,rfl⟩
      exact ⟨x,x.property,hx⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem translated (s t : ℝ) (w : ι ⊕ ι → ℝ) :
    E.Z s (FiniteShift.translate (E.vector 0) t w) = t * E.covariance s 0 + E.Z s w := by
  rw [← E.vector_inner]
  unfold Z FiniteShift.score FiniteShift.translate
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem positive (s t : ℝ) : 0 < E.covariance s t := by
  rw [E.covariance_identity]
  have hs := E.info_pos s
  have ht := E.info_pos t
  unfold amplitude
  positivity

theorem touch_null (K : Set ℝ) (hK : IsCompact K) (b : ℝ) (hb : b ≠ 0) :
    standard (ι ⊕ ι) {w | (∃ x ∈ K, E.Z x w = 0) ∧ (∀ x ∈ K, 0 ≤ b * E.Z x w)} = 0 := by
  apply translate_null (E.vector 0)
  · apply MeasurableSet.inter (E.hit_closed K hK).measurableSet
    have hh (x : ℝ) : Continuous (E.Z x) := by
      unfold Z FiniteShift.score
      fun_prop
    change MeasurableSet {w | ∀ x ∈ K, 0 ≤ b * E.Z x w}
    rw [Set.setOf_forall]
    refine IsClosed.measurableSet (isClosed_iInter fun x => ?_)
    rw [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_const.mul (hh x))
  · intro t u htu
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨⟨x,hx,hxt⟩,ht⟩ ⟨⟨y,hy,hyu⟩,hu⟩
    have hz := hu x hx
    have hv := ht y hy
    rw [E.translated] at hz hv hxt hyu
    have h₁ : 0 ≤ b*(u-t) := by
      apply nonneg_of_mul_nonneg_left _ (E.positive x 0)
      linear_combination hz + b * hxt
    have h₂ : 0 ≤ b*(t-u) := by
      apply nonneg_of_mul_nonneg_left _ (E.positive y 0)
      linear_combination hv + b * hyu
    exact (mul_ne_zero hb (sub_ne_zero.mpr (Ne.symm htu))) (by linarith)

assert_kernel_only touch_null
end Experiment
end TetraStereo.Engine.RingSaddle.Spectral
