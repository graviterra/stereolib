import TetraStereo.Engine.RingRotorSplitBiasNewFuturePair

/-! # The first ultimate minimum as a measurable record -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

structure FirstLow (ω : BrownianPath) : Prop where
  nonneg : 0 ≤ seenFirst ω
  hit : ω.value (seenFirst ω) = -observedOffset ω
  bound : ∀ u, 0 ≤ u → -observedOffset ω ≤ ω.value u
  first : ∀ u, 0 ≤ u → ω.value u = -observedOffset ω → seenFirst ω ≤ u

theorem Process.first_record (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, FirstLow ω := by
  have hn : ∀ᵐ ω ∂P.law x, observedOffset ω ≠ 0 := by
    letI : NoAtoms (expMeasure (2*x)) := by unfold expMeasure gammaMeasure; infer_instance
    rw [← ae_map_iff (offset_seen.mono P.whole_sub le_rfl).aemeasurable
      (show MeasurableSet {x : ℝ | x ≠ 0} from (measurableSet_singleton _).compl),
      P.offset_law hx]
    simp [ae_iff]
  filter_upwards [P.offset_eq hx,P.seenFirst_eq hx,P.drift_path x,P.saturates hx,hn]
    with ω ho ht hp hw hz
  obtain ⟨K,hK,h⟩ := hw
  have ha := (h K le_rfl).2.2
  have hl : Extrema.low (track atTime ω) K = -shortfall ω := by
    unfold topAt at ha
    linarith [hp.range_eq hK.le]
  obtain ⟨u,hu,he⟩ := hp.low_attained K
  let A := {t | 0 ≤ t ∧ ω.value t = -shortfall ω}
  have hc : IsClosed A := (isClosed_le continuous_const continuous_id).inter
    (isClosed_eq ω.con continuous_const)
  have hA : IsLeast A (minimumTime ω) :=
    hc.isLeast_csInf ⟨u,hu.1,he.trans hl⟩ ⟨0,fun _ h => h.1⟩
  have hb : BddBelow (track atTime ω '' Ici 0) := by
    by_contra h'
    rw [ho,shortfall,Real.sInf_of_not_bddBelow h',neg_zero] at hz
    exact hz rfl
  refine ⟨ht.symm ▸ hA.1.1,by rw [ht,ho]; exact hA.1.2,?_,?_⟩
  · intro u hu
    rw [ho,shortfall,neg_neg]
    exact csInf_le hb ⟨u,hu,rfl⟩
  intro u hu he
  rw [ht]
  exact hA.2 ⟨hu,by rwa [ho] at he⟩

def dropThrough (a : ℝ) (ω : BrownianPath) := peak (-atTime) a ω

theorem drop_meas (ha : 0 ≤ a) : Measurable[BrownianPath.observed a] (dropThrough a) := by
  letI := BrownianPath.observed a
  exact peak_measurable (B := -atTime) ha (fun s hs => ((visible _ hs.1).mono
    (BrownianPath.observed.mono hs.2) le_rfl).neg) (fun ω => ω.con.neg)

theorem drop_le (ω : BrownianPath) (hu : s ∈ Icc 0 a) :
    -dropThrough a ω ≤ ω.value s := by
  rw [neg_le]
  exact le_csSup ((isCompact_Icc.image ω.con.neg).bddAbove) ⟨s,hu,rfl⟩

theorem drop_attained (ω : BrownianPath) (ha : 0 ≤ a) :
    ∃ u ∈ Icc 0 a, ω.value u = -dropThrough a ω := by
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := a)).image ω.con.neg
  obtain ⟨u,hu,he⟩ := hc.sSup_mem ⟨_,0,⟨le_rfl,ha⟩,rfl⟩
  exact ⟨u,hu,by change -ω.value u = dropThrough a ω at he; linarith⟩

assert_kernel_only Process.first_record
end TetraStereo.Engine.RingSaddle.Wiener
