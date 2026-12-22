import TetraStereo.Engine.RingRotorSplitAffinityApprox

/-! # The summable Hellinger-deficit direction of the product law test -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Affinity

variable {X : Type*} [MeasurableSpace X]
variable {p q : ℕ → Measure X} {u : ℕ → X → ℝ}
    [∀ i, IsProbabilityMeasure (p i)] [∀ i, IsProbabilityMeasure (q i)]


private theorem continuous_mass {Y : Type*} [MeasurableSpace Y] {ν μ : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ν ≤ μ) :
    Continuous (fun s : MeasuredSets μ => ν.real s) := by
  let f : MeasuredSets μ → MeasuredSets ν := fun s => ⟨s.1, s.2⟩
  have hf : LipschitzWith 1 f := by
    intro s t
    rw [ENNReal.coe_one, one_mul]
    exact Measure.le_iff'.mp h _
  exact (MeasuredSets.lipschitzWith_measureReal (μ := ν)).continuous.comp hf.continuous

theorem extend {ν μ : Measure (ℕ → X)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {b : ℝ}
    (h : ∀ (I : Finset ℕ) (A : Set (I → X)), MeasurableSet A →
      ν.real (I.restrict ⁻¹' A) ≤ 2*μ.real (I.restrict ⁻¹' A) + b)
    (E : Set (ℕ → X)) (hE : MeasurableSet E) : ν.real E ≤ 2*μ.real E + b := by
  let T := MeasuredSets (μ + ν)
  have hp := continuous_mass (show μ ≤ μ + ν from Measure.le_iff'.mpr fun s =>
    by simp [Measure.add_apply])
  have hq := continuous_mass (show ν ≤ μ + ν from Measure.le_iff'.mpr fun s =>
    by simp [Measure.add_apply])
  have hc : IsClosed {s : T | ν.real s ≤ 2*μ.real s + b} :=
    isClosed_le hq ((continuous_const.mul hp).add continuous_const)
  let α := fun _ : ℕ => X
  have hd := dense_of_generateFrom_isSetRing (μ := μ + ν)
    (isSetRing_measurableCylinders (α := α))
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (univ_mem_measurableCylinders α), by simp⟩ generateFrom_measurableCylinders.symm
  refine closure_minimal ?_ hc (hd ⟨E,hE⟩)
  intro s hs
  obtain ⟨I,U,hU,he⟩ := (mem_measurableCylinders _).mp hs
  change ν.real (s : Set _) ≤ 2*μ.real s + b
  rw [he]
  exact h I U hU

variable (h : ∀ i, Tilt (p i) (q i) (u i))
include h

theorem absolute (hs : Summable (loss p u)) : Measure.infinitePi q ≪ Measure.infinitePi p := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE h0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    (hs.hasSum.eventually (lt_mem_nhds (show (∑' i, loss p u i) - ε/4 <
      ∑' i, loss p u i by linarith)))
  let R := fun x => (root u J x)^2
  let μ := (Measure.infinitePi p).withDensity (fun x => ENNReal.ofReal (R x))
  have hi : Integrable R (Measure.infinitePi p) := (square h J).1
  haveI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have hm : μ.real E = 0 := by
    rw [measureReal_def,show μ E = 0 from withDensity_absolutelyContinuous _ _ h0]
    simp
  suffices (Measure.infinitePi q).real E ≤ 2*μ.real E + ε by simpa [hm] using this
  refine extend (fun I A ha => ?_) E hE
  let K := I ∪ J
  have hj : J ⊆ K := subset_union_right
  have hI : I ⊆ K := subset_union_left
  let g : (K → X) → I → X := fun x i => x ⟨i,hI i.2⟩
  have hg : Measurable g := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hb := approx h K J hj _ (hg ha)
  have hi' : (∑ i ∈ K, loss p u i) ≤ ∑' i, loss p u i :=
    hs.sum_le_tsum K fun i _ => sub_nonneg.mpr (h i).bounds.2
  have ht : 4*(∑ i ∈ K \ J, loss p u i) ≤ ε := by
    have hlow : (∑' i, loss p u i) - ε/4 < ∑ i ∈ J, loss p u i := hJ J le_rfl
    rw [← sum_sdiff hj] at hi'
    linarith
  have he : μ.real (I.restrict ⁻¹' A) = ∫ x in I.restrict ⁻¹' A, R x ∂Measure.infinitePi p := by
    rw [measureReal_def,density hi (fun _ => sq_nonneg _) ((Finset.measurable_restrict I) ha),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  rw [he]
  exact hb.trans (add_le_add le_rfl ht)

assert_kernel_only extend
assert_kernel_only absolute
end TetraStereo.Engine.RingSaddle.Affinity
