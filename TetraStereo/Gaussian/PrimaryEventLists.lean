import TetraStereo.Gaussian.PrimaryGeneric
import TetraStereo.Gaussian.PrimaryDensities

/-!
# Graviterra — local compression from positive-measure events

The comparison for a fixed old list only needs its two integrable rank
functions. Require the independent-list calculation on positive-measure
events, where ordinary order continuity can be used. Almost every point
admits sufficiently sharp event tests at every accuracy. There is no
assumption of pointwise order continuity on all labels. The common
exceptional set obtained at the end concerns one countable sequence of
lists, such as the prefixes of one fixed pencil.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open MeasureTheory Filter
variable {K X : Type*} [Field K] [MeasurableSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {n : ℕ} {m c : X → ℝ}

structure EventLists (K : Type*) [Field K] (μ : Measure X) (n : ℕ) (m c : X → ℝ) where
  old : Integrable m μ
  new : Integrable c μ
  event : ∀ s : Set X, MeasurableSet s → 0 < μ.real s →
    ListTest K n (∫ x in s, m x ∂μ) (∫ x in s, c x ∂μ)

namespace EventLists
universe u v w

/-- At each scale the witness uses the field and order universes of the event tests. -/
abbrev fibre (_D : EventLists.{_,_,u,v,w} K μ n m c) (x : X) :=
  LocalList.{_,w,v,u} K n (m x) (c x)

theorem positive (s : Set X) : ∀ᵐ x ∂μ, x ∈ s → 0 < μ.real s := by
  by_cases h : μ s = 0
  · have e : ∀ᵐ x ∂μ, x ∉ s := by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using h
    exact e.mono (fun _ hx hs => (hx hs).elim)
  exact Eventually.of_forall fun _ _ =>
    lt_of_le_of_ne measureReal_nonneg (((measureReal_ne_zero_iff (measure_ne_top μ s)).mpr h).symm)

theorem localize (D : EventLists K μ n m c) :
    ∀ᵐ x ∂μ, Nonempty (D.fibre x) := by
  let f := D.old.aemeasurable.mk m
  let g := D.new.aemeasurable.mk c
  have mf : Measurable f := D.old.aemeasurable.measurable_mk
  have mg : Measurable g := D.new.aemeasurable.measurable_mk
  let E := fun p q : ℚ => {x | f x < p} ∩ {x | (q:ℝ) < g x}
  have ae : ∀ᵐ x ∂μ, ∀ p q, x ∈ E p q → 0 < μ.real (E p q) :=
    ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => positive _
  have ef : m =ᵐ[μ] f := D.old.aemeasurable.ae_eq_mk
  have eg : c =ᵐ[μ] g := D.new.aemeasurable.ae_eq_mk
  filter_upwards [ae,ef,eg] with x hx fx gx
  refine ⟨fun ε h => ?_⟩
  apply Classical.choice
  obtain ⟨p,hp,pε⟩ := exists_rat_btwn (show m x < m x + ε by linarith)
  obtain ⟨q,hq,qε⟩ := exists_rat_btwn (show c x - ε < c x by linarith)
  have mem : x ∈ E p q := ⟨fx.symm.trans_lt hp,qε.trans_eq gx⟩
  have hs : MeasurableSet (E p q) := (measurableSet_lt mf measurable_const).inter
    (measurableSet_lt measurable_const mg)
  have pos := hx p q mem
  refine ⟨⟨_,_,_,pos,?_,?_,D.event _ hs pos⟩⟩
  · rw [mul_comm,← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on_ae D.old.integrableOn (integrable_const _).integrableOn hs
    filter_upwards [ef] with y hy
    intro hy'
    exact (hy.trans_lt hy'.1).le.trans pε.le
  rw [mul_comm,← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on_ae (integrable_const _).integrableOn D.new.integrableOn hs
  filter_upwards [eg] with y hy
  intro hy'
  exact hq.le.trans (hy'.2.trans_eq hy.symm).le

theorem all {m c : ℕ → X → ℝ} (D : ∀ n, EventLists K μ n (m n) (c n)) :
    ∀ᵐ x ∂μ, Nonempty (∀ n, (D n).fibre x) :=
  (ae_all_iff.mpr fun n => (D n).localize).mono
    fun _ hx => ⟨fun n => Classical.choice (hx n)⟩

end EventLists
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.EventLists.localize
#print axioms Graviterra.Primary.Chain.EventLists.all
