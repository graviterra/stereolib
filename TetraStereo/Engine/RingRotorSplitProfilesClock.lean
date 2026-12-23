import TetraStereo.Engine.RingRotorSplitProfilesAccuracy

/-! # Uniform profiles through any fixed derivative order in outer probability -/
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


theorem Process.clock_profiles
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v)
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hb : 0 < b) (hd : b < d) (j : ℕ) (p q : ℝ) {t ε : ℝ}
    (ht : 0 < t) (ht' : t < 1/2) (he : 0 < ε) :
    Tendsto (fun n => μ {ω |
      let K := tail ha (SplitExit.walk (X n ω)) 0 (N n)
      ¬((∀ k ≤ j, Accurate K (b*L n) (d*L n) k p q ε) ∧
        Paired K (b*L n) (d*L n) t ε)}) atTop (𝓝 0) := by
  apply rare_clock_event hv hl hs hn hu hz hm hm' hLaw
  filter_upwards [H.tracking_profiles hb hd] with ω hω
  intro r _ w hw hn'
  obtain ⟨A,_,_,h⟩ := hω
  obtain ⟨_,R,_,hp,hR⟩ := h ha hw hn'
  have hall := eventually_all.mpr fun k : Fin (j+1) =>
    hp.accurate hw.scale hR k.val p q ht ht' he
  exact hall.mono fun _ h => not_not.mpr
    ⟨fun k hk => (h ⟨k,Nat.lt_succ_of_le hk⟩).1,(h 0).2⟩

assert_kernel_only Process.clock_profiles
end TetraStereo.Engine.RingSaddle.Wiener
