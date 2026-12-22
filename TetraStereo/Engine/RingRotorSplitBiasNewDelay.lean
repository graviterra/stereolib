import TetraStereo.Engine.RingRotorSplitBiasNewSign
import TetraStereo.Engine.RingRotorSplitResponseDelay
import TetraStereo.Engine.RingRotorSplitWienerLast

/-! # Path regularity under arbitrary drift -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath
variable [IsProbabilityMeasure μ] {c : ℝ}

theorem Process.drift_path (P : Process μ ℱ B) (k : ℝ) :
    ∀ᵐ ω ∂P.law k, Extrema.Path (track atTime ω) := by
  have hh := ae_all_iff.mpr (fun n : ℕ => P.drift_arrives (show 0 ≤ (n:ℝ) by positivity) k)
  filter_upwards [hh] with ω hw
  refine ⟨ω.con,fun c => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (2*c)
  obtain ⟨u,hu,s,hs,h⟩ := hw n
  have he := abs_sub_le (atTime u ω) (atTime 0 ω) (atTime s ω)
  rw [abs_sub_comm (atTime 0 ω)] at he
  rcases le_total c |atTime u ω - atTime 0 ω| with hx|hx
  · exact ⟨u,hu,hx⟩
  · exact ⟨s,hs.1,show c ≤ |atTime s ω - atTime 0 ω| by linarith⟩

theorem Process.drift_delay (P : Process μ ℱ B) (k : ℝ) (hc : 0 < c) :
    ∀ᵐ ω ∂P.law k, ∀ δ > 0, ∃ d > c, time atTime d ω < time atTime c ω + δ := by
  let r := fun n : ℕ => c + 1/((n:ℝ)+1)
  have hr (n) : c < r n := lt_add_of_pos_right _ (by positivity)
  have hr' (n) : r n ≤ c+1 :=
    add_le_add_right (div_le_self (by norm_num) (by simp)) _
  let g := fun ω => ⨅ n, time atTime (r n) ω
  have Q := P.canonical
  have hm : Measurable[Q.history (c+1)] g :=
    Measurable.iInf fun n => (Q.time_seen _).mono (Q.history_mono (hr' n)) le_rfl
  have ht := (Q.time_seen c).mono (Q.history_mono (show c ≤ c+1 by linarith)) le_rfl
  have hg : ∀ᵐ ω ∂P.law k, g ω ≤ time atTime c ω := by
    apply P.drift_ae (show 0 ≤ c+1 by linarith) k (measurableSet_le hm ht)
    filter_upwards [Q.path,Q.no_delay hc] with ω hp hd
    change g ω ≤ time atTime c ω
    by_contra! hh
    obtain ⟨d,hcd,hd'⟩ := hd _ (sub_pos.mpr hh)
    have hlim : Tendsto r atTop (𝓝 c) := by
      simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add c
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hcd)).exists
    have h₁ : g ω ≤ time atTime (r n) ω := ciInf_le
      ⟨0, by rintro _ ⟨i,rfl⟩; exact hp.hit_nonneg _⟩ n
    have h₂ : time atTime (r n) ω ≤ time atTime d ω := hp.hit_mono hn.le
    linarith
  filter_upwards [hg] with ω hw
  intro δ hd
  by_contra! hh
  exact (lt_add_of_pos_right (time atTime c ω) hd).not_ge
    ((le_ciInf (fun n => hh _ (hr n))).trans hw)

assert_kernel_only Process.drift_path
assert_kernel_only Process.drift_delay
end TetraStereo.Engine.RingSaddle.Wiener
