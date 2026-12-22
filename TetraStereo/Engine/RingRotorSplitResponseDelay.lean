import TetraStereo.Engine.RingRotorSplitWienerDuration
import TetraStereo.Engine.RingRotorSplitWienerSeen

/-!
# Absence of a delay to the right of each deterministic Brownian range

The first moment alone suffices. The event may depend on the level.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {c : ℝ}

theorem Process.no_delay (H : Process μ ℱ B) (hc : 0 < c) :
    ∀ᵐ ω ∂μ, ∀ δ > 0, ∃ d > c, time B d ω < time B c ω + δ := by
  let r := fun n : ℕ => c + 1/((n:ℝ)+1)
  have hr (n) : c < r n := lt_add_of_pos_right _ (by positivity)
  let g := fun ω => ⨅ n, time B (r n) ω
  have hl : time B c ≤ᵐ[μ] g := by
    filter_upwards [H.path] with ω hp
    exact le_ciInf (fun n => hp.hit_mono (hr n).le)
  have hu (n) : g ≤ᵐ[μ] time B (r n) := by
    filter_upwards [H.path] with ω hp
    exact ciInf_le ⟨0, by rintro _ ⟨i,rfl⟩; exact hp.hit_nonneg _⟩ n
  have hi (n) := (H.range_square (hc.trans (hr n)).le).1
  have hg : Integrable g μ := by
    refine (hi 0).mono' (Measurable.iInf (fun n => H.time_meas (r n))).aestronglyMeasurable ?_
    filter_upwards [H.path,hl,hu 0] with ω hp hw hx
    rw [Real.norm_eq_abs,abs_of_nonneg ((hp.hit_nonneg c).trans hw)]
    exact hx
  have ht : Tendsto r atTop (𝓝 c) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add c
  have hi' := (H.range_square hc.le).1
  have he : time B c =ᵐ[μ] g := by
    apply (integral_eq_iff_of_ae_le hi' hg hl).mp
    refine le_antisymm (integral_mono_ae hi' hg hl) ?_
    rw [H.duration hc]
    apply ge_of_tendsto' ((ht.pow 2).div_const 2)
    intro n
    rw [← H.duration (hc.trans (hr n))]
    exact integral_mono_ae hg (hi n) (hu n)
  filter_upwards [he] with ω hw
  intro δ hd
  by_contra! hh
  exact (lt_add_of_pos_right (time B c ω) hd).not_ge
    ((le_ciInf (fun n => hh _ (hr n))).trans hw.ge)

assert_kernel_only Process.no_delay
end TetraStereo.Engine.RingSaddle.Wiener
