import TetraStereo.Engine.RingRotorSplitProfilesCentered

/-! # Information ratios at all measured roots in outer probability -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


theorem Process.clock_gains
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v)
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hb : 0 < b) (hd : b < d) (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => μ {ω |
      let K := tail ha (SplitExit.walk (X n ω)) 0 (N n)
      ¬(∀ x ∈ roots K (b*L n) (d*L n), GainAt K x T ε)}) atTop (𝓝 0) := by
  apply rare_clock_event hv hl hs hn hu hz hm hm' hLaw
  filter_upwards [H.strict_tables hb hd] with ω hω
  intro r _ w hw hn'
  obtain ⟨A,_,ht,hq⟩ := hω
  let u := rising (track B ω)
  obtain ⟨_,R,hr,hR⟩ := ordered_roots ha hw (H.continuous ω) hn' A u hd.le ht hq
  have hall (i : A) : ∀ᶠ n in atTop, GainAt (tail ha (SplitExit.walk (X (r n) (w n))) 0
      (N (r n))) (R n i) T ε := by
    obtain ⟨_,_,_,_,h⟩ := (ht i i.2).2.band ha hw (H.continuous ω) hn'
    exact h.ratio (hr i) (hR.mono fun _ hh => hh.2.2 i) T he
  filter_upwards [eventually_all.mpr hall,hR] with n hn hs'
  apply not_not.mpr
  intro x hx
  obtain ⟨i,rfl⟩ := (hs'.2.1 ▸ hx : x ∈ Set.range (R n))
  exact hn i

assert_kernel_only Process.clock_gains
end TetraStereo.Engine.RingSaddle.Wiener
