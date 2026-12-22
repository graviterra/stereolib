import TetraStereo.Engine.RingRotorSplitBiasNewEmbeddedTV

/-! # Successive bounded-displacement samples as genuine path stopping times -/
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

structure Epoch where
  tick : BrownianPath → ℝ
  done : Set BrownianPath
  stop : Stop observed tick done
  bounded : ∃ b > 0, ∀ t ≥ 0, ∀ ω, |atTime (cap tick done t ω) ω| ≤ b

def initial : Epoch where
  tick := fun _ => 0
  done := univ
  stop := ⟨fun _ _ => le_rfl,by intro t ht; simp [reached,ht]⟩
  bounded := ⟨1,one_pos,fun t ht ω => by simp [cap,reached,ht,atTime,ω.start]⟩

namespace Epoch
variable (T : Epoch)
def distance (t : ℝ) (ω : BrownianPath) :=
  |atTime t ω - atTime (cap T.tick T.done t ω) ω|

theorem distance_cont (ω : BrownianPath) : Continuous (track T.distance ω) :=
  (ω.con.sub (ω.con.comp (cap_continuous _ _ _))).abs

theorem distance_meas (ht : 0 ≤ t) : Measurable[observed t] (T.distance t) := by
  have hm := T.stop.sample ht visible (show ∀ ω, Continuous (track atTime ω) from fun ω => ω.con)
  letI := observed t
  exact ((visible t ht).sub hm).abs

def active (a : ℝ) (ω : BrownianPath) := {s | 0 ≤ s ∧ a ≤ T.distance s ω}
def completes (a : ℝ) : Set BrownianPath := {ω | (T.active a ω).Nonempty}
def arrival (a : ℝ) (ω : BrownianPath) := sInf (T.active a ω)

theorem first_arrival (hω : ω ∈ T.completes a) :
    IsLeast (T.active a ω) (T.arrival a ω) := by
  have h : IsClosed (T.active a ω) :=
    isClosed_Ici.inter (isClosed_le continuous_const (T.distance_cont ω))
  exact h.isLeast_csInf hω ⟨0,fun _ ht => ht.1⟩

theorem arrival_stop (a : ℝ) : Stop observed (T.arrival a) (T.completes a) := by
  refine ⟨fun _ h => (T.first_arrival h).1.1,?_⟩
  intro t ht
  have hm (s : ℝ) (hs : s ∈ Icc 0 t) : Measurable[observed t] (T.distance s) :=
    (T.distance_meas hs.1).mono (observed.mono hs.2) le_rfl
  have he : reached (T.arrival a) (T.completes a) t =
      {ω | a ≤ peak T.distance t ω} := by
    ext ω
    have hc := (isCompact_Icc : IsCompact (Icc (0:ℝ) t)).image (T.distance_cont ω)
    constructor
    · intro hw
      have hh := T.first_arrival hw.1
      exact hh.1.2.trans (le_csSup hc.bddAbove ⟨_,⟨hh.1.1,hw.2⟩,rfl⟩)
    intro hw
    obtain ⟨u,hu,he⟩ := hc.sSup_mem ⟨_,0,⟨le_rfl,ht⟩,rfl⟩
    have h : u ∈ T.active a ω := ⟨hu.1,le_trans hw he.ge⟩
    exact ⟨⟨u,h⟩,((T.first_arrival ⟨u,h⟩).2 h).trans hu.2⟩
  rw [he]
  letI := observed t
  exact measurableSet_le measurable_const (peak_measurable ht hm T.distance_cont)

theorem before (ha : 0 < a) : Before T.tick T.done (T.arrival a) (T.completes a) := by
  intro t _ ω hw
  have hh := (T.first_arrival hw.1).1.2
  apply reached_mono hw.2
  by_contra hn
  rw [distance,cap,if_neg hn,sub_self,abs_zero] at hh
  exact ha.not_ge hh

assert_kernel_only arrival_stop
assert_kernel_only before
end Epoch
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
