import TetraStereo.Engine.RingRotorSplitArcSeparate
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # A single Borel decoder, valid on every decreasing square-summable list -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Complex Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Spectrum

lemma good_set : MeasurableSet {r : ℕ → ℝ | Good r} := by
  have ha : MeasurableSet {r : ℕ → ℝ | StrictAnti r} := by
    have he : {r : ℕ → ℝ | StrictAnti r} =
        ⋂ n : ℕ, {r | r (n+1) < r n} := by
      ext r
      simp only [mem_setOf_eq,mem_iInter]
      exact ⟨fun h i => h (Nat.lt_succ_self i),strictAnti_nat_of_succ_lt⟩
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have hb : MeasurableSet {r : ℕ → ℝ | Summable (fun i => (r i)^2)} := by
    have he : {r : ℕ → ℝ | Summable (fun i => (r i)^2)} =
        ⋃ k : ℕ, ⋂ n : ℕ, {r | ∑ i ∈ Finset.range n, (r i)^2 ≤ (k:ℝ)} := by
      ext r
      simp only [mem_setOf_eq,mem_iUnion,mem_iInter]
      constructor
      · intro hr
        obtain ⟨k,hk⟩ := exists_nat_gt (∑' i, (r i)^2)
        exact ⟨k,fun n => (hr.sum_le_tsum _ (fun i _ => sq_nonneg _)).trans hk.le⟩
      · rintro ⟨k,hk⟩
        exact summable_of_sum_range_le (fun _ => sq_nonneg _) hk
    rw [he]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      measurableSet_le (by fun_prop) measurable_const
  have hc : MeasurableSet {r : ℕ → ℝ | ∀ i, 0 < r i} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply _)
  exact hc.inter (ha.inter hb)

def eligible := {q : ℝ × (ℕ → ℝ) | Good q.2}

def queries (q : eligible) (n : ℕ) := curve q.val.1 q.val.2 (probe n)

theorem query_meas : Measurable queries := by
  refine measurable_pi_lambda _ fun n => ?_
  let p := fun (u : Finset ℕ) (q : eligible) =>
    ∏ i ∈ u, cosh ((probe n : ℂ) * q.val.2 i)
  have hm : Measurable fun q : eligible => prod q.val.2 (probe n) := by
    apply measurable_of_tendsto_metrizable (f := fun u => p (Finset.range u))
    · intro u
      exact Finset.measurable_fun_prod _ fun i _ => by fun_prop
    · exact tendsto_pi_nhds.mpr fun q => (multiply q.property.2.2 (probe n)).hasProd.tendsto_prod_nat
  exact Measurable.mul (by fun_prop) hm

lemma query_inj : Function.Injective queries := by
  intro q p h
  have hr := recover (s := q.val.1) (t := p.val.1) q.property p.property (congrFun h)
  apply Subtype.ext
  refine Prod.ext ?_ hr
  have he := congrFun (interpolate (s := q.val.1) (t := p.val.1) q.property p.property
    (congrFun h)) 1
  unfold curve at he
  rw [hr,one_mul,one_mul] at he
  have hz : prod p.val.2 1 ≠ 0 := nonzero p.property.2.2 fun i => by
    rw [one_mul,← ofReal_cosh,ofReal_ne_zero]
    exact (Real.cosh_pos _).ne'
  have hx := mul_right_cancel₀ hz he
  rw [← ofReal_exp,← ofReal_exp,ofReal_inj,Real.exp_eq_exp] at hx
  exact hx

theorem decode : ∃ D : (ℕ → ℂ) → ℝ × (ℕ → ℝ), Measurable D ∧ ∀ q : eligible, D (queries q) = q.val := by
  have h : MeasurableSet eligible := measurable_snd good_set
  haveI := h.standardBorel
  obtain ⟨D,hm,hd⟩ := (query_meas.measurableEmbedding query_inj).exists_measurable_extend
    measurable_subtype_coe (fun _ => inferInstance)
  exact ⟨D,hm,fun q => congrFun hd q⟩

assert_kernel_only decode
end TetraStereo.Engine.RingSaddle.Spectrum
