import TetraStereo.Engine.RingRotorSplitAffinityTensor

/-! # Likelihoods on coordinate events and overlap of two finite prefixes -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Affinity

variable {X : Type*} [MeasurableSpace X]
variable {p q : ℕ → Measure X} {u : ℕ → X → ℝ}
    [∀ i, IsProbabilityMeasure (p i)] [∀ i, IsProbabilityMeasure (q i)]


def root (u : ℕ → X → ℝ) (I : Finset ℕ) (x : ℕ → X) := ∏ i ∈ I, u i (x i)
def loss (p : ℕ → Measure X) (u : ℕ → X → ℝ) (i : ℕ) := 1 - ∫ y, u i y ∂p i

theorem prod_int (I : Finset ℕ) (hm : ∀ i, Measurable (u i))
    (hi : ∀ i, Integrable (u i) (p i)) :
    Integrable (root u I) (Measure.infinitePi p) ∧
    (∫ x, root u I x ∂Measure.infinitePi p) = ∏ i ∈ I, ∫ z, u i z ∂p i := by
  let F (x : I → X) := ∏ i : I, u i (x i)
  have hf : Measurable F :=
    Finset.measurable_prod _ (fun i _ => (hm i).comp (measurable_pi_apply i))
  have he : root u I = F ∘ I.restrict := by
    ext x
    exact (prod_attach I (fun i => u i (x i))).symm
  rw [he]
  constructor
  · apply (integrable_map_measure hf.aestronglyMeasurable (Finset.measurable_restrict I).aemeasurable).mp
    rw [Measure.infinitePi_map_restrict]
    exact Integrable.fintype_prod (fun i : I => hi i)
  · change (∫ x, F (I.restrict x) ∂Measure.infinitePi p) = _
    rw [integral_restrict_infinitePi (s := I) p hf.aestronglyMeasurable]
    unfold F
    rw [integral_fintype_prod_eq_prod (fun i : I => u i)]
    exact prod_attach I (fun i => ∫ z, u i z ∂p i)

variable (h : ∀ i, Tilt (p i) (q i) (u i))
include h

theorem marginal (I : Finset ℕ) (A : Set (I → X)) (ha : MeasurableSet A) :
    (Measure.infinitePi q).real (I.restrict ⁻¹' A) =
      ∫ x in I.restrict ⁻¹' A, (root u I x)^2 ∂Measure.infinitePi p := by
  let F (x : I → X) := ∏ i : I, u i (x i)
  have ht := tensor (fun i : I => h i)
  have hf : Measurable F := ht.meas
  rw [← map_measureReal_apply (Finset.measurable_restrict I) ha,
     Measure.infinitePi_map_restrict,ht.law A ha,← integral_indicator ha,
     ← integral_restrict_infinitePi (s := I) p
       (((hf.pow_const 2).indicator ha).aestronglyMeasurable)]
  rw [← integral_indicator ((Finset.measurable_restrict I) ha)]
  apply integral_congr_ae
  filter_upwards with x
  have he : root u I x = F (I.restrict x) :=
    (prod_attach I (fun i => u i (x i))).symm
  by_cases hx : I.restrict x ∈ A
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (show x ∈ I.restrict ⁻¹' A from hx),he]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem
      (show x ∉ I.restrict ⁻¹' A from hx)]

theorem square (I : Finset ℕ) :
    Integrable (fun x => (root u I x)^2) (Measure.infinitePi p) ∧
      (∫ x, (root u I x)^2 ∂Measure.infinitePi p) = 1 := by
  have ht := prod_int I (fun i => (h i).meas.pow_const 2) (fun i => (h i).integrable)
  have he : root (fun i x => u i x ^ 2) I = fun x => (root u I x)^2 := by
    ext x
    simp only [root,Finset.prod_pow]
  simp only [he,Tilt.one (h _),prod_const_one] at ht
  exact ht

theorem mixed (I J : Finset ℕ) (he : J ⊆ I) :
    Integrable (fun x => root u I x * root u J x) (Measure.infinitePi p) ∧
    (∫ x, root u I x * root u J x ∂Measure.infinitePi p) =
      ∏ i ∈ I \ J, (1 - loss p u i) := by
  let f (i : ℕ) := if i ∈ J then fun x => (u i x)^2 else u i
  have hm (i) : Measurable (f i) := by
    unfold f
    split
    · exact (h i).meas.pow_const 2
    · exact (h i).meas
  have hi (i) : Integrable (f i) (p i) := by
    unfold f
    split
    · exact (h i).integrable
    · exact (h i).mean
  have hp : (fun x => root u I x * root u J x) = root f I := by
    ext x
    unfold root
    rw [← prod_sdiff he,← prod_sdiff (f := fun i => f i (x i)) he,mul_assoc]
    congr 1
    · exact prod_congr rfl fun i hi => by rw [show f i = u i by simp [f,(mem_sdiff.mp hi).2]]
    · rw [← sq,← Finset.prod_pow]
      exact prod_congr rfl fun i hi => by simp [f,hi]
  rw [hp]
  refine ⟨(prod_int I hm hi).1,(prod_int I hm hi).2.trans ?_⟩
  rw [← prod_sdiff he]
  have hh : ∏ i ∈ J, ∫ z, f i z ∂p i = 1 := prod_eq_one fun i hi => by
    simp only [f,if_pos hi]
    exact (h i).one
  rw [hh,mul_one]
  exact prod_congr rfl fun i hi => by simp [f,(mem_sdiff.mp hi).2,loss]

assert_kernel_only prod_int
assert_kernel_only marginal
assert_kernel_only square
assert_kernel_only mixed
end TetraStereo.Engine.RingSaddle.Affinity
