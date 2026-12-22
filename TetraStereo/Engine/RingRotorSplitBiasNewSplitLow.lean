import TetraStereo.Engine.RingRotorSplitBiasNewFirstLow

/-! # Deterministic split at the first global minimum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

theorem FirstLow.split {ω : BrownianPath} (h : FirstLow ω) (ha : 0 ≤ a)
    (hf : FirstLow (afterPath a ω)) :
    (a < seenFirst ω ↔ atTime a ω + dropThrough a ω < observedOffset (afterPath a ω)) ∧
    (a < seenFirst ω → observedOffset ω = observedOffset (afterPath a ω) - atTime a ω ∧
      seenFirst ω = a + seenFirst (afterPath a ω)) := by
  let F := afterPath a ω
  have hu := add_nonneg ha hf.nonneg
  have hh : ω.value (a + seenFirst F) - atTime a ω = -observedOffset F := hf.hit
  have hb := h.bound (a + seenFirst F) hu
  have hl : observedOffset F - atTime a ω ≤ observedOffset ω := by linarith
  have sat (ht : a < seenFirst ω) :
      observedOffset ω = observedOffset F - atTime a ω ∧ seenFirst ω = a + seenFirst F := by
    have he : F.value (seenFirst ω - a) = -observedOffset ω - atTime a ω := by
      change ω.value (a + (seenFirst ω - a)) - atTime a ω = _
      rw [add_sub_cancel,h.hit]
    have he' : -observedOffset F ≤ F.value (seenFirst ω - a) :=
      hf.bound _ (sub_nonneg.mpr ht.le)
    have hs : observedOffset ω = observedOffset F - atTime a ω := by linarith
    have hl' : seenFirst F ≤ seenFirst ω - a :=
      hf.first _ (sub_nonneg.mpr ht.le) (by rw [he,hs]; ring)
    have hg := h.first (a + seenFirst F) hu (by linarith)
    exact ⟨hs,by linarith⟩
  refine ⟨⟨?_,?_⟩,sat⟩
  · intro ht
    obtain ⟨u,hu',he⟩ := drop_attained ω ha
    have hu'' := h.bound _ hu'.1
    change atTime a ω + dropThrough a ω < observedOffset F
    by_contra! hn
    have h' := h.first _ hu'.1 (by linarith [(sat ht).1] : ω.value u = -observedOffset ω)
    exact ht.not_ge (h'.trans hu'.2)
  intro ht
  by_contra! hn
  have hd := drop_le ω (show seenFirst ω ∈ Icc 0 a from ⟨h.nonneg,hn⟩)
  change atTime a ω + dropThrough a ω < observedOffset F at ht
  linarith [h.hit]

theorem Process.split_low (P : Process μ ℱ B) (hx : 0 < x) (ha : 0 ≤ a) :
    ∀ᵐ ω ∂P.law x, FirstLow ω ∧ FirstLow (afterPath a ω) := by
  have hm : MeasurePreserving (afterPath a) (P.law x) (P.law x) :=
    ⟨afterPath_meas ha,P.future_dist ha x⟩
  exact (P.first_record hx).and (hm.quasiMeasurePreserving.ae (P.first_record hx))

assert_kernel_only FirstLow.split
assert_kernel_only Process.split_low
end TetraStereo.Engine.RingSaddle.Wiener
