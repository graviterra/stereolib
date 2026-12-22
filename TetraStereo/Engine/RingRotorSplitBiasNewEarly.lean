import TetraStereo.Engine.RingRotorSplitBiasNewFull
import TetraStereo.Engine.RingRotorSplitWienerProductCurve

/-! # A stopped-history realization converging to the first ultimate minimum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x c : ℝ}

def observedEarly (c : ℝ) (ω : BrownianPath) :=
  limsup (fun n => time atTime (priorLevel atTime c n ω) ω) atTop

def minimumTime (ω : BrownianPath) :=
  Extrema.firstTime (track atTime ω) (-shortfall ω)

private theorem lim_count (u : ℕ → ℕ → Ω → ℝ) (v : ℕ → Ω → ℕ)
    (hu : ∀ n j, Measurable (u n j)) (hv : ∀ n, Measurable (v n)) :
    Measurable (fun ω => limsup (fun n => u n (v n ω) ω) atTop) := by
  refine Measurable.limsup (f := fun n ω => u n (v n ω) ω) fun n => ?_
  have h : Measurable (fun p : ℕ × Ω => u n p.1 p.2) :=
    measurable_from_prod_countable_right fun i => hu n i
  exact h.comp ((hv n).prodMk measurable_id)

theorem Process.early_history (P : Process μ ℱ B) (hc : 0 < c) :
    Measurable[P.canonical.history c] (observedEarly c) := by
  have Q := P.canonical
  have hm (n) := (Q.turnCell_seen hc n).mono (Q.data_sub _) le_rfl
  have ht (n j) := (Q.time_seen _).mono
    (Q.history_mono (priorGrid_mem hc n j).2.le) le_rfl
  exact lim_count (m := Q.history c) (fun n j ω => time atTime (priorGrid c n j) ω) (turnCell atTime c) ht hm

theorem Process.early_record (P : Process μ ℱ B) (k : ℝ) (hc : 0 < c) :
    ∀ᵐ ω ∂P.law k, observedEarly c ω = earlier atTime c ω ∧
      0 ≤ observedEarly c ω ∧
      max (Extrema.firstTime (track atTime ω) (topAt atTime c ω))
        (Extrema.firstTime (track atTime ω) (Extrema.low (track atTime ω) c)) =
          time atTime c ω := by
  filter_upwards [P.drift_path k,P.drift_valid k hc,P.drift_enumeration k hc] with ω hp hv he
  have hm : IsGreatest (Extrema.turns (track atTime ω) 0 c) (ranges atTime c ω 0) := by
    rw [← he]
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hv.ordered.antitone (Nat.zero_le i)
  have hh := hp.last_turn hm
  have ht : observedEarly c ω = time atTime (ranges atTime c ω 0) ω :=
    ((hp.hit_left (hv.positive 0)).comp (priorLevel_left hv)).limsup_eq
  exact ⟨ht.trans hh.1.symm,ht.symm ▸ hp.hit_nonneg _,hh.2⟩

theorem Process.minimum_eventual (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, ∀ᶠ n in atTop,
      observedEarly (horizon n) ω = minimumTime ω := by
  filter_upwards [P.drift_path x,P.saturates hx,ae_all_iff.mpr
    (fun n => P.early_record x (horizon_pos n))] with ω hp hw he
  obtain ⟨K,_,h⟩ := hw
  filter_upwards [horizon_limit.eventually (eventually_ge_atTop K)] with n hn
  obtain ⟨_,hv,ht⟩ := h _ hn
  have hl : Extrema.low (track atTime ω) (horizon n) = -shortfall ω := by
    unfold topAt at ht
    linarith [hp.range_eq (horizon_pos n).le]
  have hm := (he n).2.2
  have he' : Extrema.firstTime (track atTime ω) (topAt atTime (horizon n) ω) =
      time atTime (horizon n) ω := by
    rw [← hv]
    exact hp.time_endpoint (horizon_pos n)
  rw [← he'] at hm
  unfold topAt at hm
  rw [(he n).1,earlier,Extrema.early,min_eq_right (max_eq_left_iff.mp hm),hl,minimumTime]

assert_kernel_only Process.early_history
assert_kernel_only Process.minimum_eventual
end TetraStereo.Engine.RingSaddle.Wiener
