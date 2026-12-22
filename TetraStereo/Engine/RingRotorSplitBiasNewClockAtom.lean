import TetraStereo.Engine.RingRotorSplitBiasNewEpochLaw

/-! # The embedded clock has the prescribed independent binary word law -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open BrownianPath
variable {a t : ℝ} {ω : BrownianPath}

variable {N : ℕ} {L δ d : ℝ} {ν : Measure (Word N)} [IsProbabilityMeasure ν]

structure Binary (ν : Measure (Word N)) (L δ : ℝ) : Prop where
  mean : ∀ i, (∫ w, signAt i w ∂ν) = δ/L
  indep : iIndepFun signAt ν

omit [IsProbabilityMeasure ν] in
theorem Binary.clock (h : Binary ν L δ) : ClockLaw ν L δ :=
  ⟨h.mean,fun _ _ hij => h.indep.indepFun hij⟩

theorem Binary.entry (h : Binary ν L δ) (i : Fin N) (b : Bool) :
    ν.real {w | w i = b} = chance (δ/L) b := by
  let S := {w : Word N | w i = true}
  have hm : MeasurableSet S := (Set.to_countable _).measurableSet
  have hh : signAt i = fun w => 2*S.indicator (1 : Word N → ℝ) w - 1 := by
    ext w
    cases hw : w i <;> norm_num [signAt,S,hw]
  have he := h.mean i
  rw [hh,integral_sub Integrable.of_finite (integrable_const _),integral_const_mul,
    integral_indicator_one hm,integral_const,probReal_univ,one_smul] at he
  cases b
  · rw [show {w : Word N | w i = false} = Sᶜ by ext; simp [S],
      probReal_compl_eq_one_sub hm]
    simp only [chance,Bool.false_eq_true,if_false]
    linarith
  change ν.real S = (1+δ/L)/2
  linarith

theorem Binary.atom (h : Binary ν L δ) (w : Word N) :
    ν.real {w} = ∏ i, chance (δ/L) (w i) := by
  let E := fun i => {v : Word N | v i = w i}
  have hs (i : Fin N) : MeasurableSet[(inferInstanceAs (MeasurableSpace ℝ)).comap (signAt i)]
      (E i) := by
    refine ⟨{signAt i w},measurableSet_singleton _,?_⟩
    ext v
    cases hv : v i <;> cases hw : w i <;> norm_num [signAt,E,hv,hw]
  have he : {w} = ⋂ i, E i := by
    ext v
    simp [E,funext_iff]
  rw [he,measureReal_def,h.indep.meas_iInter hs,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => h.entry i _

variable [IsProbabilityMeasure μ]
theorem sampled_law (P : Process μ ℱ B) (hν : Binary ν L δ) (hL : 0 < L)
    (hu : δ/L ∈ Ioo (0:ℝ) 1) (hd : exp (2*d*(1/L)) = (1+δ/L)/(1-δ/L)) :
    (P.law d).map (sampled (show 0 < 1/L by positivity) N) = ν := by
  have ha : 0 < 1/L := by positivity
  haveI : IsProbabilityMeasure ((P.law d).map (sampled ha N)) :=
    Measure.isProbabilityMeasure_map (sampled_meas ..).aemeasurable
  apply Measure.ext_of_singleton
  intro w
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    ((sampled_atom P ha hu hd w).trans (hν.atom w).symm)

assert_kernel_only Binary.clock
assert_kernel_only sampled_law
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
