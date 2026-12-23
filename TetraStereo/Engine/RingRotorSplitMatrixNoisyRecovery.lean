import TetraStereo.Engine.RingRotorSplitMatrixNoisyCeiling

/-! # One decoder for every normalized vector, or no perfect decoder -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Coupled
variable {ι : Type} [Fintype ι] (M : Coupled ι) (s : ℕ → ℝ × ℝ)

theorem recover (hs : ∀ i, 0 ≤ (s i).2) (hv : visible M.a s) (q : ι → ℝ) :
    ∃ D : (ι → Record) → ι → ℝ, Measurable D ∧ ∀ d, ∀ᵐ y ∂M.full s q d, D y = d := by
  obtain ⟨R,hR,hr⟩ := recovery_of_unbounded cut_meas (free_prefixes M.a hs)
    ((unbounded_iff hs _).mpr hv)
  let F := (M.transformAll s 0 q (M.f 0 q)).symm
  refine ⟨fun y i => R (F y i),measurable_pi_lambda _ (fun i =>
    hR.comp ((measurable_pi_apply i).comp F.measurable)),fun d => ?_⟩
  have hh (i : ι) : ∀ᵐ y ∂M.full s q d, R (F y i) = d i := by
    have he : (M.full s q d).map (Function.eval i ∘ F) = freeStream M.a s (d i) := by
      rw [← Measure.map_map (measurable_pi_apply i) F.measurable]
      unfold F
      rw [M.adjusted_full]
      exact (measurePreserving_eval (fun j => freeStream M.a s (d j)) i).map_eq
    have h := hr (d i)
    rw [← he] at h
    exact ae_of_ae_map ((measurable_pi_apply i).comp F.measurable).aemeasurable h
  exact (ae_all_iff.mpr hh).mono fun _ h => funext h

theorem singular (hs : ∀ i, 0 ≤ (s i).2) (hv : visible M.a s) (q : ι → ℝ)
    {u v : ι → ℝ} (huv : u ≠ v) : M.full s q u ⟂ₘ M.full s q v := by
  obtain ⟨D,hD,hd⟩ := M.recover s hs hv q
  refine ⟨{y | D y = v}, measurableSet_eq_fun hD measurable_const, ?_, ae_iff.mp (hd v)⟩
  apply measure_mono_null _ (ae_iff.mp (hd u))
  exact fun y hy he => huv (he.symm.trans hy)

theorem recover_iff [Nonempty ι] (hs : ∀ i, 0 ≤ (s i).2) (q : ι → ℝ) :
    (∃ D : (ι → Record) → ι → ℝ, Measurable D ∧ ∀ d, ∀ᵐ y ∂M.full s q d, D y = d) ↔
      visible M.a s := by
  refine ⟨?_,fun hv => M.recover s hs hv q⟩
  rintro ⟨D,_,hD⟩
  by_contra h
  have he := (M.bounded s hs h q 1 0).1
  have ht : ∀ᵐ y ∂M.full s q 1, D y = 0 := he.ae_le (hD 0)
  obtain ⟨y,hy,hy'⟩ := (ht.and (hD 1)).exists
  exact zero_ne_one (hy.symm.trans hy')

theorem one_positive (hs : ∀ i, 0 ≤ (s i).2) {k : ℕ} (hk : 0 < (s k).2)
    (q u v : ι → ℝ) : M.full s q u ≪ M.full s q v :=
  (M.bounded s hs (fun h => hk.ne' (h.1 k)) q u v).1

assert_kernel_only recover
assert_kernel_only singular
assert_kernel_only recover_iff
assert_kernel_only one_positive
end Coupled

end TetraStereo.Engine.RingSaddle.Launch.Parallel
