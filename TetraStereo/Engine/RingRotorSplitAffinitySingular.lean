import TetraStereo.Engine.RingRotorSplitAffinityAbsolute
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Bounding any common submeasure by the finite product affinity -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Affinity

variable {X : Type*} [MeasurableSpace X]
variable {p q : ℕ → Measure X} {u : ℕ → X → ℝ}
    [∀ i, IsProbabilityMeasure (p i)] [∀ i, IsProbabilityMeasure (q i)]


theorem common {P Q R : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {r : X → ℝ} (h : Tilt P Q r) (hp : R ≤ P) (hq : R ≤ Q) :
    R.real Set.univ ≤ ∫ x, r x ∂P := by
  haveI : IsFiniteMeasure R := isFiniteMeasure_of_le P hp
  let E := {x | r x ≤ 1}
  have he : MeasurableSet E := measurableSet_le h.meas measurable_const
  have ha : R.real E ≤ Q.real E :=
    ENNReal.toReal_mono (measure_ne_top Q E) (Measure.le_iff'.mp hq E)
  have hb : R.real Eᶜ ≤ P.real Eᶜ :=
    ENNReal.toReal_mono (measure_ne_top P Eᶜ) (Measure.le_iff'.mp hp Eᶜ)
  rw [h.law E he] at ha
  rw [← measureReal_add_measureReal_compl he,← integral_add_compl he h.mean]
  apply add_le_add
  · exact ha.trans (setIntegral_mono_on h.integrable.integrableOn h.mean.integrableOn he
      (fun x hx => by change r x ^ 2 ≤ r x; nlinarith [h.pos x,show r x ≤ 1 from hx]))
  · apply hb.trans
    rw [← setIntegral_one_eq_measureReal]
    exact setIntegral_mono_on (integrable_const _).integrableOn h.mean.integrableOn he.compl
      (fun x hx => le_of_not_ge hx)

variable (h : ∀ i, Tilt (p i) (q i) (u i))
include h

theorem common_bound {R : Measure (ℕ → X)} (hp : R ≤ Measure.infinitePi p)
    (hq : R ≤ Measure.infinitePi q) (I : Finset ℕ) :
    R.real Set.univ ≤ Real.exp (-(∑ i ∈ I, loss p u i)) := by
  have hm := Measure.map_mono hp (Finset.measurable_restrict I)
  have hn := Measure.map_mono hq (Finset.measurable_restrict I)
  rw [Measure.infinitePi_map_restrict] at hm hn
  have ht := common (tensor (fun i : I => h i)) hm hn
  rw [map_measureReal_apply (Finset.measurable_restrict I) MeasurableSet.univ,
    Set.preimage_univ,integral_fintype_prod_eq_prod (fun i : I => u i)] at ht
  rw [← sum_neg_distrib,Real.exp_sum,← prod_attach I,← univ_eq_attach]
  refine ht.trans (prod_le_prod (fun i _ => (h i).bounds.1) ?_)
  intro i _
  exact le_trans (le_of_eq (by unfold loss; ring)) (Real.add_one_le_exp (-loss p u i))

theorem singular (hs : ¬ Summable (loss p u)) :
    Measure.infinitePi p ⟂ₘ Measure.infinitePi q := by
  apply Measure.mutuallySingular_of_disjoint
  intro R hp hq
  haveI : IsFiniteMeasure R := isFiniteMeasure_of_le _ hp
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := loss p u) (fun i => sub_nonneg.mpr (h i).bounds.2)).mp hs
  have hl := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have he : R.real Set.univ ≤ 0 := ge_of_tendsto hl (Eventually.of_forall
    fun n => common_bound h hp hq (Finset.range n))
  have hz := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm he measureReal_nonneg)
  exact le_bot_iff.mpr (Measure.measure_univ_eq_zero.mp hz)

assert_kernel_only common
assert_kernel_only common_bound
assert_kernel_only singular
end TetraStereo.Engine.RingSaddle.Affinity
