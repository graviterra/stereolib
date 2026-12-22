import TetraStereo.Engine.RingRotorSplitOneStep
import TetraStereo.Engine.RingRotorSplitCompact

/-! # Full scalar classification with arbitrary nonnegative added variances
A single added displacement at any finite step removes perfect recovery.
In all remaining cases the exact series, including the first gain, decides.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Scheme
open MeasureTheory ProbabilityTheory Bridge Set Filter Topology

variable (M : Scheme) (s : ℕ → ℝ × ℝ) (q : ℝ)

theorem bounded_case (hs : ∀ i, 0 ≤ (s i).2) (h : ¬ visible M.a s) :
    let J := ⨆ n, precision M.a (segment s 0 n)
    Tendsto (fun n => precision M.a (segment s 0 n)) atTop (𝓝 J) ∧
    GaussianExperiment (M.full s q) (terminal (M.full s q) J) J ∧
    ∀ u v, M.full s q u ≪ M.full s q v ∧ 0 < testingError u v J ∧
      OptimalError (M.full s q u) (M.full s q v) (testingError u v J) := by
  rw [← unbounded_iff hs] at h
  push Not at h
  obtain ⟨B,hB⟩ := h
  have hp := M.full_prefixes s q hs
  have hu : ∀ n, precision M.a (segment s 0 n) ≤ B := fun n => (hB n).le
  have he := hp.bounded_experiment hu
  exact ⟨tendsto_atTop_ciSup hp.monotone ⟨B,by rintro _ ⟨n,rfl⟩; exact hu n⟩,he,
    fun u v => ⟨hp.absolute hu u v, normalCDF_pos _, he.testing u v⟩⟩

theorem recover_iff (hs : ∀ i, 0 ≤ (s i).2) :
    (∃ D : Record → ℝ, Measurable D ∧ ∀ d, ∀ᵐ y ∂M.full s q d, D y = d) ↔ visible M.a s := by
  refine ⟨?_,fun h => M.full_recovery s q hs ((unbounded_iff hs _).mpr h)⟩
  rintro ⟨D,_,hD⟩
  by_contra h
  have he := ((M.bounded_case s q hs h).2.2 1 0).1
  have ht : ∀ᵐ y ∂M.full s q 1, D y = 0 := he.ae_le (hD 0)
  obtain ⟨y,hy,hy'⟩ := (ht.and (hD 1)).exists
  exact zero_ne_one (hy.symm.trans hy')


theorem single_perturbation (hs : ∀ i, 0 ≤ (s i).2) {k : ℕ} (hk : 0 < (s k).2) :
    (¬ ∃ D : Record → ℝ, Measurable D ∧ ∀ d, ∀ᵐ y ∂M.full s q d, D y = d) ∧
    ∃ J, GaussianExperiment (M.full s q) (terminal (M.full s q) J) J ∧
      ∀ u v, M.full s q u ≪ M.full s q v ∧ 0 < testingError u v J ∧
        OptimalError (M.full s q u) (M.full s q v) (testingError u v J) := by
  have hn : ¬ visible M.a s := fun h => hk.ne' (h.1 k)
  exact ⟨mt (M.recover_iff s q hs).mp hn,_,(M.bounded_case s q hs hn).2⟩

end TetraStereo.Engine.RingSaddle.Launch.Scheme
