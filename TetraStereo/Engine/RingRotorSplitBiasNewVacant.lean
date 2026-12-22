import TetraStereo.Engine.RingRotorSplitBiasNewInitialFisher

/-! # Void events in an actual drifted turn process -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

def vacant (c d : ℝ) := {ω | turnsSeen atTime c d ω = 0}

def lastBelow (c d : ℝ) := {ω | ranges atTime d ω 0 < c}

theorem Process.vacant_meas (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d) :
    MeasurableSet[P.canonical.history d] (vacant c d) :=
  (P.canonical.sign_chain.count_meas hc hd) (measurableSet_singleton _)

theorem Process.lastBelow_meas (P : Process μ ℱ B) (c : ℝ) (hd : 0 < d) :
    MeasurableSet[switchData atTime d] (lastBelow c d) :=
  measurableSet_lt ((measurable_pi_apply 0).comp (P.canonical.data_restart hd).meas)
    measurable_const

theorem Process.vacant_ae (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d) (x : ℝ) :
    vacant c d =ᵐ[P.law x] lastBelow c d := by
  have hp := hc.trans hd
  filter_upwards [P.drift_path x,P.drift_valid x hp,P.drift_enumeration x hp] with ω hw hv he
  have h := Switch.count_eq (Y := orientation atTime) (ω := ω) hw (fun _ _ => rfl) hc hd
  change (turnsSeen atTime c d ω = 0) = (ranges atTime d ω 0 < c)
  rw [turnsSeen,h,ncard_eq_zero (hw.turns_finite hc hd.le)]
  apply propext
  constructor
  · intro hz
    by_contra! hn
    have hm := mem_range_self (f := ranges atTime d ω) 0
    rw [he] at hm
    exact (eq_empty_iff_forall_notMem.mp hz _) ⟨⟨hn,hm.1.2⟩,hm.2⟩
  intro hn
  apply eq_empty_of_forall_notMem
  intro u hu
  have hm : u ∈ range (ranges atTime d ω) := by
    rw [he]
    exact ⟨⟨hc.le.trans hu.1.1,hu.1.2⟩,hu.2⟩
  obtain ⟨i,rfl⟩ := hm
  exact (hv.ordered.antitone (Nat.zero_le i)).trans_lt hn |>.not_ge hu.1.1

theorem Process.scaled_switch (P : Process μ ℱ B) (hc : 0 < c) (hx : 0 < x)
    {A : Set BrownianPath} (hA : MeasurableSet[switchData atTime c] A) :
    (∫ ω in A, scaled c x ω ∂P.law 0) = (P.law x).real A / x := by
  have Q := P.canonical
  have ht := (Q.curve_test_iff hc _ _).mp (Q.curve_tilt hc hx.ne')
  rw [measureReal_def,P.drift_stopped hc.le (Q.data_sub c _ hA),
    ← measureReal_def,Q.tilt_real hc.le,ht _ hA,← integral_div]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [Q.lap_completion hc] with ω hw
  rw [scaled,likelihoodScale_eq hx hc,hw _ (by positivity),show 2*(x^2/2) = x^2 by ring,
    sqrt_sq_eq_abs,abs_of_pos hx]

theorem Process.vacant_mass (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d) (hx : 0 < x) :
    (∫ ω in vacant c d, scaled d x ω ∂P.law 0) = (P.law x).real (vacant c d) / x := by
  rw [measureReal_congr (P.vacant_ae hc hd x),setIntegral_congr_set (P.vacant_ae hc hd 0)]
  exact P.scaled_switch (hc.trans hd) hx (P.lastBelow_meas c (hc.trans hd))

assert_kernel_only Process.vacant_mass
end TetraStereo.Engine.RingSaddle.Wiener
