import TetraStereo.Engine.RingRotorSplitStorageBalls

/-! # Exact records and the all-launch statement at finite width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (D : Device ι)
variable (H : CompactSteps S)

def clear (ι : Type*) : Device ι where
  radius := fun _ => 0
  nonneg _ := le_rfl
  grid := fun _ => false
  origin := 0

include H

lemma clear_law (u : Phase ι) : (clear ι).law S u = S.law u := by
  have h : (clear ι).sensor.output S u = S.positions u ∘ Prod.fst := by
    funext x n i
    simp [Sensor.output,clear,sensor,reading]
  rw [law,Sensor.law,h,Sensor.bath,← Measure.map_map (S.measurable_positions u H.regular)
    measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  rfl

theorem exact_finite (h : Summable (fun n => scale S (n+1)^2)) (u v : Phase ι) :
    Class (S.law u) (S.law v) := by
  rw [← clear_law H u,← clear_law H v]
  exact (clear ι).finite_energy H h u v

theorem exact_infinite (h : ¬ Summable (fun n => scale S (n+1)^2)) :
    ∃ T : Record ι → ι → ℝ, Measurable T ∧
      ∀ᵐ w ∂white (ι × ℕ), ∀ u, T (S.positions u w) = mid S 0 u := by
  have hs : Summable (fun n => (clear ι).mesh n / |scale S (n+1)|) := by
    simp [mesh,clear]
  let B := (clear ι).budget H h hs
  obtain ⟨T,hm,ht⟩ := B.decode
  refine ⟨T,hm,?_⟩
  filter_upwards [ht] with w hw u
  have he : B.Fits (S.positions u w) (S.positions u w) :=
    fun n => by simp [B,budget,clear]
  simpa [correction] using hw u (S.positions u w) he

theorem all_iff [Nonempty ι]
    (h : ¬ Summable (fun n => scale S (n+1)^2))
    {L : NNReal} (hl : ∀ n, AntilipschitzWith L (frame S n))
    (ho : ∀ n, Function.Surjective (frame S n)) {W : ℝ} (hW : ∀ n, D.radius n ≤ W) :
    (∀ u v, Class (D.law S u) (D.law S v)) ↔ ¬ Summable (D.weight S) := by
  refine ⟨fun hm hs => ?_, fun hd u v => D.unlimited H hl ho hW u v hd⟩
  have he := ((D.comparison H h hs (level S 0) (level S 1)).1.mp
    (hm (level S 0) (level S 1)).1)
  rw [mid_level,mid_level] at he
  exact zero_ne_one he

assert_kernel_only exact_finite
assert_kernel_only exact_infinite
assert_kernel_only all_iff

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
