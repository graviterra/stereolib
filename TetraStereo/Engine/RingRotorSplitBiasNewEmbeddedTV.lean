import TetraStereo.Engine.RingRotorSplitBiasNewWalkTail

/-! # Finite explicit error between a Gaussian-blurred log precision panel and the ideal curve -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open SplitExit Extrema
variable {N M : ℕ} {α L c : ℝ} {w : Word N} {f : ℝ → ℝ} {τ : ℕ → ℝ}

open BrownianPath
variable [IsProbabilityMeasure μ] {I : Type} [Fintype I] {q : I → Ioi (0:ℝ)}
  {d δ C σ : ℝ} {clock : BrownianPath → Word N}

theorem embedded_tv (P : Process μ ℱ B) (hα : 0 < α) (hs : 0 < σ)
    (hL : 0 < L) (hM : 0 < M) (hn : M ≤ N) (hC : C*L ≤ M/(2*L))
    (hq : ∀ i, (q i:ℝ) ≤ C) (hδ : 1 ≤ δ) (hd : δ ≤ d)
    (hc : Measurable clock) (hν : ClockLaw ((P.law d).map clock) L δ)
    (h : ∀ᵐ x ∂P.law d, ∃ τ, Embedded (clock x) L M (track atTime x) τ)
    {E : Set (I → ℝ)} (hE : MeasurableSet E) :
    |(finiteLaw hα L q σ ((P.law d).map clock)).real E -
      ((panelLaw P q σ δ).map Prod.snd).real E| ≤
      4*L^2/M + √(Fintype.card I) * cost α L M / (2*σ) + (d-δ)/d := by
  haveI : IsProbabilityMeasure ((P.law d).map clock) :=
    Measure.isProbabilityMeasure_map hc.aemeasurable
  have hm : MeasurableSet {w : Word N | height w M < C*L} := (Set.to_countable _).measurableSet
  have hb := height_tail hν hδ hL hM hn hC
  rw [map_measureReal_apply hc hm] at hb
  refine le_trans (coupled_tv (path := id) P hα hs (cost_nonneg hα hL hM) hc measurable_id
    Measure.map_id (one_pos.trans_le hδ) hd (hc hm) ?_ hE)
    (add_le_add_left (add_le_add_left hb _) _)
  filter_upwards [P.drift_path d,h] with x hx h₁ h₂ i
  obtain ⟨τ,hτ⟩ := h₁
  exact hτ.growing hα hL hM hn hx (le_of_not_gt h₂) _ ⟨(q i).property,hq i⟩

assert_kernel_only embedded_tv
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
