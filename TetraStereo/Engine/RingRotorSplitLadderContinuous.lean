import TetraStereo.Engine.RingRotorSplitLadderUnit
import TetraStereo.Engine.RingRotorSplitBiasNewPEnvelope

/-! # Rice identity for the continuous version on the same infinite stream -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair infoAt info_pos)
open Launch (Bath stream)
open Spectral
open TetraStereo.Engine.RingSaddle.Profile (energy)
variable (S : ℕ → Pair) (i : ℕ)

theorem entire_nonzero (s : ℝ) : ∀ᵐ ω ∂stream, entire S i s ω ≠ 0 := by
  haveI : NoAtoms Launch.normal := noAtoms_gaussianReal one_ne_zero
  have hl : stream.map (entire S i s) = Launch.normal := by
    simpa [Launch.normal] using full_pair S i s s 1 0
  have h : stream ((entire S i s) ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply (entire_meas ..) (measurableSet_singleton _),hl]
    exact measure_singleton _
  rw [ae_iff]
  simpa only [not_not,Set.preimage, Set.mem_singleton_iff] using h

local instance curveStream : MeasurableSpace C(ℝ,ℝ) := borel _
local instance curveStreamBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem continuous_rice (h : Profile.Admissible (infoAt S i))
    (hb : ∀ᵐ ω ∂stream, Mesh.Both (fullPath S i ω)) {l r : ℝ} (hl : l < r) :
    (∫⁻ ω, Mesh.roots (fullPath S i ω) l r ∂stream) =
      ENNReal.ofReal (∫ t in l..r, Profile.Block.angular (infoAt S i) t) ∧
      ∀ᵐ ω ∂stream, Mesh.roots (fullPath S i ω) l r < ⊤ := by
  let Y := fullPath S i
  have hm (t) : Measurable (fun ω => Y ω t) :=
    (continuous_eval_const t).measurable.comp (fullPath_meas S i)
  have hz (t) : ∀ᵐ ω ∂stream, Y ω t ≠ 0 := by
    filter_upwards [fullPath_eval S i t,entire_nonzero S i t] with ω hw hn
    exact ne_of_eq_of_ne hw hn
  have hp (s t) : Arc.PairLaw stream (fun ω => Y ω s) (fun ω => Y ω t) (rho S i s t) := by
    intro a b
    refine (Measure.map_congr ?_).trans (full_pair S i s t a b)
    filter_upwards [fullPath_eval S i s,fullPath_eval S i t] with ω hs ht
    exact congrArg₂ (fun u v => a*u + b*v) hs ht
  let E : ScoreCurve stream := ⟨infoAt S i,h,fun t ω => Y ω t,hm,fun ω => (Y ω).continuous,
    hb,hz,hp,full_bound S i⟩
  exact ⟨E.rice hl,E.count_finite hl⟩

assert_kernel_only entire_nonzero
assert_kernel_only continuous_rice
end TetraStereo.Engine.RingSaddle.Vary
