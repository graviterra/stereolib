import TetraStereo.Engine.RingRotorSplitMarkedLaw

/-! # Uniform conclusions in probability for all the roots
Outer probability allows the bad event to quantify over any set of levels. -/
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

theorem rare_clock_event

    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v)
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    {E : ℕ → Set Ω}
    (good : ∀ᵐ ω ∂ν, ∀ r : ℕ → ℕ, Tendsto r atTop atTop → ∀ w : ℕ → Ω,
      Tracks (track B ω) (fun i => SplitExit.walk (X (r i) (w i))) (L ∘ r) v →
      Long (N ∘ r) (L ∘ r) v → ∀ᶠ i in atTop, w i ∉ E (r i)) :
    Tendsto (fun n => μ (E n)) atTop (𝓝 0) := by
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  change _ ≤ (0 : ENNReal)
  rw [← measure_empty (μ := ν)]
  apply event_bound_ennreal hm hm' hLaw
  filter_upwards [good,hz] with ω hh he
  intro r hr w hw hbad
  obtain ⟨i,hi⟩ := (hh r hr w (on_nodes (f := track B ω) hu hv hl hs hr he hw)
    (fun T hT => hr.eventually (hn _ hT))).exists
  exact (hi (hbad i)).elim

theorem Process.simple_roots
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v)
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hb : 0 < b) (hd : b < d) :
    Tendsto (fun n => μ {ω | ¬sound (tail ha (SplitExit.walk (X n ω)) 0 (N n))
      (b*L n) (d*L n)}) atTop (𝓝 0) := by
  apply rare_clock_event hv hl hs hn hu hz hm hm' hLaw
  filter_upwards [H.strict_tables hb hd] with ω ht
  intro r _ w hw hn'
  exact (strictOn.transfer ht ha hw (H.continuous ω) hn' hd.le).1.mono
    fun _ h => not_not.mpr h

theorem Process.marks_poisson (H : Process ν ℱ B) (hb : 0 < b) (hd : b < d)
    (k : ℕ) :
    ν.real {ω | (marks (track B ω) b d).1 = k} =
      exp (-log (d/b)) * log (d/b)^k / k.factorial := by
  have hp := H.turn_law hb hd univ MeasurableSet.univ k
  rw [univ_inter,probReal_univ,one_mul] at hp
  refine (measureReal_congr ?_).trans hp
  filter_upwards [H.path] with ω hf
  change ((marks (track B ω) b d).1 = k) = ((Extrema.turns (track B ω) b d).ncard = k)
  simp [marks,limiting,turnSetList,hf.turns_finite hb hd.le,Set.ncard_eq_toFinset_card]

assert_kernel_only Process.simple_roots
assert_kernel_only Process.marks_poisson
end TetraStereo.Engine.RingSaddle.Wiener
