import TetraStereo.Engine.RingRotorSplitBiasNewCutoff

/-!
# Saturation at the ultimate minimum from range likelihoods

The argument uses only continuity and eventual upper expansion after the last
turn. In particular, it makes no decomposition at the time of the minimum.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock Extrema
variable [IsProbabilityMeasure μ] {x c K : ℝ} {f : ℝ → ℝ}

def shortfall (ω : BrownianPath) := - sInf (track atTime ω '' Ici 0)
def switches (ω : BrownianPath) := {r | Switch (track atTime ω) r}

private theorem late (h : Path f) (t : ℝ) (K : ℝ) :
    ∃ c ≥ K, t ≤ hit f c := by
  obtain ⟨b,hb⟩ : BddAbove ((fun t => |f t|) '' Icc 0 t) := (isCompact_Icc.image h.cont.abs).bddAbove
  let c := max K (b+b+1)
  refine ⟨c,le_max_left _ _,?_⟩
  by_contra! hl
  obtain ⟨u,hu,v,hv,he⟩ := (h.hit_le_iff c t).mp hl.le
  have h₁ : |f u| ≤ b := hb ⟨u,hu,rfl⟩
  have h₂ : |f v| ≤ b := hb ⟨v,⟨hv.1,hv.2.trans hu.2⟩,rfl⟩
  linarith [abs_sub (f u) (f v),show b+b+1 ≤ c from le_max_right _ _]

private theorem last_low (hp : Path f) (hK : 0 < K)
    (hu : ∀ c ≥ K, mark f c = 1) {c : ℝ} (hc : K ≤ c) :
    low f c = sInf (f '' Ici 0) := by
  have he (d : ℝ) (hd : c ≤ d) : low f d = low f c := by
    have hi : (∫ r in c..d, mark f r) = ∫ _ in c..d, (1:ℝ) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr =>
        hu r (hc.trans (le_of_lt (show r ∈ Ioc c d from by simpa [uIoc_of_le hd] using hr).1)))
    have hc' := hK.trans_le hc
    rw [hp.integral hc' hd, intervalIntegral.integral_const,smul_eq_mul] at hi
    linarith [hp.range_eq hc'.le,hp.range_eq (hc'.le.trans hd)]
  symm
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨t,ht,h⟩ := hp.low_attained c
    exact ⟨t,ht.1,h⟩
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨d,hd,hd'⟩ := late hp t c
    rw [← he d hd]
    exact hp.low_le ⟨ht,hd'⟩

theorem Process.saturates (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, ∃ K > 0, ∀ c ≥ K,
      Extrema.turns (track atTime ω) 0 c = switches ω ∧
      location atTime c ω = topAt atTime c ω ∧
      topAt atTime c ω = c - shortfall ω := by
  filter_upwards [P.drift_path x,P.terminal_leg hx] with ω hp h
  obtain ⟨K,hK,hs,hu⟩ := h
  have hm (c) (hc : K ≤ c) : mark (track atTime ω) c = 1 := by
    obtain ⟨n,hn,hcn⟩ := (hu.and (horizon_limit.eventually (eventually_ge_atTop c))).exists
    have he : Extrema.turns (track atTime ω) c (horizon n) = ∅ :=
      eq_empty_of_forall_notMem fun r hr => (hs r hr.2).not_ge (hc.trans hr.1.1)
    rw [← hp.unchanged (hK.trans_le hc) hcn he,mark]
    exact if_pos hn
  refine ⟨K,hK,?_⟩
  intro c hc
  have hl := last_low hp hK hm hc
  have hv : location atTime c ω = topAt atTime c ω - c*(1-mark (track atTime ω) c) :=
    hp.endpoint (hK.trans_le hc)
  refine ⟨?_,by simpa [hm c hc] using hv,?_⟩
  · ext r
    exact ⟨fun h => h.2, fun hr => ⟨⟨hr.1.le,(hs _ hr).trans_le hc⟩,hr⟩⟩
  · unfold topAt shortfall
    linarith [hp.range_eq (hK.le.trans hc)]

assert_kernel_only Process.saturates
end TetraStereo.Engine.RingSaddle.Wiener
