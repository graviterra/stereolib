import TetraStereo.Engine.RingRotorSplitBiasNewEpoch

/-! # A bounded excursion at every embedded-walk step -/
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
variable (T : Epoch)
theorem before_eq (ha : 0 < a) (ht : 0 ≤ t)
    (hn : ∀ s < t, s ∉ T.active a ω) : T.distance t ω ≤ a := by
  by_contra! h
  have hz : T.distance 0 ω = 0 := by
    have h₀ := T.stop.cap_mem (show (0:ℝ) ≤ 0 from le_rfl) ω
    rw [distance,le_antisymm h₀.2 h₀.1,sub_self,abs_zero]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht (T.distance_cont ω).continuousOn
    (show a ∈ Icc (T.distance 0 ω) (T.distance t ω) from ⟨hz.trans_le ha.le,h.le⟩)
  have hst : s < t := lt_of_le_of_ne hs.2 (fun e => h.ne (e ▸ he).symm)
  exact hn _ hst ⟨hs.1,he.ge⟩

theorem distance_le (ha : 0 < a) (hw : ω ∈ T.completes a)
    (ht : t ∈ Icc 0 (T.arrival a ω)) : T.distance t ω ≤ a :=
  T.before_eq ha ht.1 fun _ h hv => h.not_ge (ht.2.trans ((T.first_arrival hw).2 hv))

def step (ha : 0 < a) : Epoch where
  tick := T.arrival a
  done := T.completes a
  stop := T.arrival_stop a
  bounded := by
    obtain ⟨b,hb,hc⟩ := T.bounded
    refine ⟨a+b,by positivity,fun t ht ω => ?_⟩
    let u := cap (T.arrival a) (T.completes a) t ω
    have hu := ((T.arrival_stop a).cap_mem ht ω).1
    have hd : T.distance u ω ≤ a := by
      refine T.before_eq ha hu ?_
      intro s hs hm
      have hw : ω ∈ T.completes a := ⟨s,hm⟩
      have hl : T.arrival a ω ≤ s := (T.first_arrival hw).2 hm
      have hr : ω ∈ reached (T.arrival a) (T.completes a) t :=
        ⟨hw,hl.trans (hs.le.trans ((T.arrival_stop a).cap_mem ht ω).2)⟩
      exact hs.not_ge ((show u = _ from if_pos hr).le.trans hl)
    have hh := abs_sub_le (atTime u ω) (atTime (cap T.tick T.done u ω) ω) 0
    rw [sub_zero,sub_zero] at hh
    exact hh.trans (add_le_add hd (hc u hu ω))

theorem earlier (ha : 0 < a) (hw : ω ∈ (T.step ha).done) :
    ω ∈ reached T.tick T.done ((T.step ha).tick ω) :=
  T.before ha _ ((T.step ha).stop.nonnegative _ hw) ⟨hw,le_refl (T.arrival a ω)⟩

theorem jump (ha : 0 < a) (hw : ω ∈ (T.step ha).done) :
    |atTime ((T.step ha).tick ω) ω - atTime (T.tick ω) ω| = a := by
  have hu : 0 ≤ T.arrival a ω := (T.step ha).stop.nonnegative _ hw
  have hh := le_antisymm (T.distance_le ha hw ⟨hu,le_rfl⟩) (T.first_arrival hw).1.2
  rw [distance,cap,if_pos (show ω ∈ reached T.tick T.done (T.arrival a ω) from T.earlier ha hw)] at hh
  exact hh

assert_kernel_only jump
end Epoch
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
