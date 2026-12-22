import TetraStereo.Engine.RingRotorSplitRetroDiffuse

/-! # Immediate growth after deterministic times and atomlessness of the first maximum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Wiener
variable {B : ℝ → Ω → ℝ} {ℋ : Filtration ℝ m} [IsProbabilityMeasure μ] {s t : ℝ}

def afterTime (B : ℝ → Ω → ℝ) (t u : ℝ) (ω : Ω) := B (t+u) ω - B t ω

def afterFiltration (ℋ : Filtration ℝ m) (t : ℝ) : Filtration ℝ m where
  seq u := ℋ (t+u)
  mono' _ _ h := ℋ.mono (by gcongr)
  le' _ := ℋ.le _

omit [IsProbabilityMeasure μ] in
theorem after_process (P : Process μ ℋ B) (ht : 0 ≤ t) :
    Process μ (afterFiltration ℋ t) (afterTime B t) := by
  refine ⟨fun ω => by simp [afterTime],?_,?_,?_,?_⟩
  · intro u hu
    exact (P.adapted _ (add_nonneg ht hu)).sub
      ((P.adapted _ ht).mono (ℋ.mono (le_add_of_nonneg_right hu)) le_rfl)
  · intro ω
    exact ((P.continuous ω).comp (continuous_const.add continuous_id')).sub continuous_const
  · intro u v hu huv
    simpa only [afterTime,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub] using
      P.increments _ _ (add_nonneg ht hu) (add_le_add_right huv t)
  · intro u v hu huv Y hy
    simpa only [afterTime,sub_sub_sub_cancel_right] using
      P.independent _ _ (add_nonneg ht hu) (add_le_add_right huv t) Y hy

theorem maximum_positive (P : Process μ ℋ B) (hr : 0 < r) :
    ∀ᵐ ω ∂μ, 0 < Extrema.high (track B ω) r := by
  have hm : MeasurableSet (over B r 0) :=
    measurableSet_lt measurable_const (P.high_meas _)
  apply (mem_ae_iff_prob_eq_one hm).mpr
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact (P.uniform hr ⟨le_rfl,hr.le⟩).trans (by rw [sub_zero,div_self hr.ne'])

theorem initial_growth (P : Process μ ℋ B) :
    ∀ᵐ ω ∂μ, ∀ t > 0, ∃ u ∈ Icc 0 t, 0 < B u ω := by
  have hh := ae_all_iff.mpr fun q : {q : ℚ // 0 < (q:ℝ)} => maximum_positive P q.2
  have hn := ae_all_iff.mpr fun q : {q : ℚ // 0 < (q:ℝ)} =>
    no_predict P le_rfl q.2 (measurable_const (a := (0:ℝ)))
  filter_upwards [P.path,hh,hn] with ω hf hh hn t ht
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn ht
  have hp := abs_pos.mpr (hn ⟨q,hq⟩)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hp
  have hh' := hh ⟨r,hr⟩
  have hu : Extrema.hit (track B ω) r ≤ t := by
    refine (hf.hit_le_iff _ _).mpr ⟨q,⟨hq.le,hqt.le⟩,0,⟨le_rfl,hq.le⟩,?_⟩
    simpa only [track,P.start,sub_zero] using hr'.le
  obtain ⟨u,hm,he⟩ := hf.high_attained r
  exact ⟨u,⟨hm.1,hm.2.trans hu⟩,hh'.trans_eq he.symm⟩

theorem peak_value {f : ℝ → ℝ} (hf : Extrema.Path f) : f (peak f) = Extrema.high f 1 := by
  obtain ⟨u,hu,he⟩ := hf.high_attained 1
  have hc : IsClosed {s | 0 ≤ s ∧ f s = Extrema.high f 1} :=
    isClosed_Ici.inter (isClosed_eq hf.cont continuous_const)
  exact (hc.csInf_mem ⟨u,hu.1,he⟩ ⟨0,fun _ h => h.1⟩).2

theorem peak_diffuse (P : Process μ ℋ B) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂μ, unitMaximumTime B ω ≠ t := by
  filter_upwards [P.path,hit_diffuse P t,initial_growth (after_process P ht)] with ω hf hh hu
  intro e
  change peak (track B ω) = t at e
  have h : t < Extrema.hit (track B ω) 1 :=
    lt_of_le_of_ne (e.ge.trans (peak_window hf).2) (Ne.symm hh)
  obtain ⟨u,hm,he⟩ := hu _ (sub_pos.mpr h)
  have ht' := hf.le_high (c := 1) (t := t+u) ⟨add_nonneg ht hm.1,by linarith [hm.2]⟩
  rw [←peak_value hf,e] at ht'
  exact (sub_pos.mp he).not_ge ht'

assert_kernel_only peak_diffuse

end TetraStereo.Engine.RingSaddle.Depth
