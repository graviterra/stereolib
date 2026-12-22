import TetraStereo.Engine.RingRotorSplitBiasNewEpochTilt

/-! # Measurable signed marks at the embedded displacement times -/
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
variable (T : Epoch) (ha : 0 < a)
open Classical

def positive (ha : 0 < a) :=
  (T.step ha).done ∩ {ω | (T.step ha).value ω - T.value ω = a}

def bit (ha : 0 < a) (ω : BrownianPath) := if ω ∈ T.positive ha then true else false

theorem value_seen : Seen observed T.tick T.done T.value := by
  intro t ht
  have hm := T.stop.sample ht visible (show ∀ ω, Continuous (track atTime ω) from fun ω => ω.con)
  exact ⟨_,hm,fun _ hw => by simp [value,cap,hw]⟩

theorem knows_sign :
    Known observed (T.step ha).tick (T.step ha).done (T.positive ha) := by
  have h₁ := (T.step ha).value_seen
  have h₂ := T.value_seen.mono (T.before ha)
  have hs : Seen observed (T.step ha).tick (T.step ha).done
      (fun ω => (T.step ha).value ω - T.value ω) := by
    intro t ht
    obtain ⟨f,hf,ef⟩ := h₁ t ht
    obtain ⟨g,hg,eg⟩ := h₂ t ht
    letI := observed t
    exact ⟨_,hf.sub hg,fun _ hw => congrArg₂ (·-·) (ef hw) (eg hw)⟩
  intro t ht
  have hh := hs.known (T.step ha).stop (measurableSet_singleton a) t ht
  rwa [positive,← inter_assoc,inter_eq_self_of_subset_left
    (show reached (T.step ha).tick (T.step ha).done t ⊆ (T.step ha).done from inter_subset_left)]

theorem sign_meas : MeasurableSet (T.positive ha) := by
  have hh := (T.knows_sign ha).visible_on_finite
  rwa [inter_eq_self_of_subset_right (show T.positive ha ⊆ (T.step ha).done
    from inter_subset_left)] at hh

theorem bit_meas : Measurable (T.bit ha) :=
  Measurable.ite (T.sign_meas ha) measurable_const measurable_const

theorem bit_known (b : Bool) :
    Known observed (T.step ha).tick (T.step ha).done {ω | T.bit ha ω = b} := by
  cases b
  · intro t ht
    rw [show {ω | T.bit ha ω = false} = (T.positive ha)ᶜ by ext; simp [bit],
      ← diff_eq,show reached (T.step ha).tick (T.step ha).done t \ T.positive ha =
        reached (T.step ha).tick (T.step ha).done t \
          (reached (T.step ha).tick (T.step ha).done t ∩ T.positive ha) from by ext; simp]
    exact ((T.step ha).stop.visible t ht).diff (T.knows_sign ha t ht)
  rw [show {ω | T.bit ha ω = true} = T.positive ha by ext; simp [bit]]
  exact T.knows_sign ha

theorem bit_value (hw : ω ∈ (T.step ha).done) :
    (T.step ha).value ω = T.value ω + (if T.bit ha ω then a else -a) := by
  have hu : |(T.step ha).value ω - T.value ω| = a := T.jump ha hw
  rcases (abs_eq ha.le).mp hu with hp|hp
  · rw [bit,if_pos (show ω ∈ T.positive ha from ⟨hw,hp⟩)]
    simp only [if_true]
    linarith
  · rw [bit,if_neg (show ω ∉ T.positive ha from fun hh => by linarith [show (T.step ha).value ω - T.value ω = a from hh.2])]
    simp only [Bool.false_eq_true,if_false]
    linarith

assert_kernel_only bit_meas
assert_kernel_only bit_known
assert_kernel_only bit_value
end Epoch
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
