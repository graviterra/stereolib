import TetraStereo.Engine.RingRotorSplitBiasNewEpochStep

/-! # Opposite drifts on any history stopped inside a bounded spatial window -/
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

namespace Epoch
variable (T : Epoch) (P : Process μ ℱ B)
variable [IsProbabilityMeasure μ] {E : Set BrownianPath}

theorem precedes :
    ∃ b > 0, (∀ t ≥ 0, ∀ ω, |atTime (cap T.tick T.done t ω) ω| ≤ b) ∧
      Before T.tick T.done (time atTime (2*b+1)) (arrived atTime (2*b+1)) := by
  obtain ⟨b,hb,hc⟩ := T.bounded
  refine ⟨b,hb,hc,fun t _ ω hw => ?_⟩
  obtain ⟨u,hu,s,hs,he⟩ := (Extrema.hit_le_iff_of_exists ω.con _ _ hw.1).mp hw.2
  by_contra hn
  have h (v : ℝ) (hv : v ∈ Icc 0 t) : |atTime v ω| ≤ b := by
    have hh := hc v hv.1 ω
    rwa [cap,if_neg (fun h' => hn (reached_mono hv.2 h'))] at hh
  change 2*b+1 ≤ |atTime u ω - atTime s ω| at he
  linarith [h u hu,h s ⟨hs.1,hs.2.trans hu.2⟩,abs_sub (atTime u ω) (atTime s ω)]

theorem done_ae (d : ℝ) : ∀ᵐ ω ∂P.law d, ω ∈ T.done := by
  obtain ⟨b,hb,_,ho⟩ := T.precedes
  have hs := P.canonical.range_stop (2*b+1)
  filter_upwards [P.drift_arrives (show 0 ≤ 2*b+1 by positivity) d] with ω hw
  exact (ho _ (hs.nonnegative _ hw) (show ω ∈ _ from ⟨hw,le_refl (time atTime (2*b+1) ω)⟩)).1

theorem tilted (hE : MeasurableSet E) (hk : Known observed T.tick T.done E) (d : ℝ) :
    (P.law d).real E = ∫ ω in E, Wiener.weight atTime d (T.tick ω) ω ∂P.law 0 := by
  obtain ⟨b,hb,hc,ho⟩ := T.precedes
  let c := 2*b+1
  have hp : 0 ≤ c := by unfold c; positivity
  have Q := P.canonical
  have hs := Q.range_stop c
  have hm : MeasurableSet[P.canonical.history c] E := ⟨hE,hk.later hs ho⟩
  rw [measureReal_def,P.drift_stopped hp hm,← measureReal_def,Q.tilt_real hp]
  exact ((Q.weight_fair d).nested T.stop hs ho hk (Q.arrival hp)
    (show 0 < exp (|d| * c)+1 by positivity)
    (fun _ => Eventually.of_forall fun ω => (Wiener.weight_le d (hs.cap_mem (by positivity) ω).1
      (Q.range_bound hp (by positivity) ω)).trans_lt (lt_add_one _))
    (fun _ => Eventually.of_forall fun ω => (Wiener.weight_le (c := c) d
      (T.stop.cap_mem (by positivity) ω).1
      ((hc _ (by positivity) ω).trans (by unfold c; linarith))).trans_lt (lt_add_one _))).symm

def value (ω : BrownianPath) := atTime (T.tick ω) ω

theorem reflect {s : ℝ} (hE : MeasurableSet E) (hk : Known observed T.tick T.done E)
    (hs : ∀ᵐ ω ∂P.law 0, ω ∈ E → T.value ω = s) (d : ℝ) :
    (P.law (-d)).real E = exp (-(2*d*s)) * (P.law d).real E := by
  rw [T.tilted P hE hk,T.tilted P hE hk,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem hE] with ω hω h
  have he : atTime (T.tick ω) ω = s := hω h
  rw [Wiener.weight,Wiener.weight,he,← exp_add]
  congr 1
  ring

assert_kernel_only done_ae
assert_kernel_only reflect
end Epoch
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
