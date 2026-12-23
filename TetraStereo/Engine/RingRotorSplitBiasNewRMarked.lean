import TetraStereo.Engine.RingRotorSplitBiasNewRCore

/-! # Jointly usable endpoint probes, true centers, and all score zero offsets -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Spectral Spectral.Experiment Response.Clock
variable {L C : ℕ → ℝ} {l r z d : ℝ}

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : (n:ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] (E : (n:ℕ) → ScoreCurve (μ n)) {R : ℕ → ℝ} {up : Bool}
    {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ} {f : ℝ → ℝ}
    {α v a b : ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem quiet_primitive (ha : 0 < α) (h : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (hi : ∀ᶠ n in atTop, (E n).K = tail ha (S n) 0 (N n))
    (hab : a ≤ b) (hq : ∀ x ∈ Icc a b, SteadyAt f x) :
    Tendsto (fun n => (E n).primitive (a*L n) (b*L n)) atTop (𝓝 0) := by
  have ht := quiet_length ha h hf hN hab hq
  unfold lengthLimit at ht
  rw [Nat.cast_zero,zero_div] at ht
  refine ht.congr' (hi.mono fun n hn => ?_)
  simp only [ScoreCurve.primitive,ScoreCurve.pace,hn,response]

/-- Any two fixed probes bracketing exactly one strict turn can be used.
Thus two neighboring intervals can use exactly the same probe where
they meet. The rotation uses the actual half-response root and holds
in mean square with the supremum over the entire interval taken first. -/
theorem SignedTurn.anchor_rotation (ha : 0 < α) (h : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (ht : SignedTurn f z up)
    (hi : ∀ᶠ n in atTop, (E n).K = tail ha (S n) 0 (N n))
    (ha' : a < z) (hb' : z < b)
    (hq : ∀ x ∈ Icc a b, x ≠ z → SteadyAt f x)
    (hz : Tendsto (fun n => R n/L n) atTop (𝓝 z))
    (hs : ∀ᶠ n in atTop, slope (response ha S N n) (R n) = 1/2) :
    Tendsto (fun n => (E n).risk (a*L n) (b*L n) (R n)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n ((E n).bad (a*L n) (b*L n) (R n) ε))
        atTop (𝓝 0) := by
  obtain ⟨l,e,ha₁,hl,he,hb₁,hc⟩ := ht.uniform_core E ha h hf hN hi ha' hb' hz hs
  have h₁ := quiet_primitive E ha h hf hN hi ha₁.le
    (fun x hx => hq x ⟨hx.1,hx.2.trans (hl.trans hb').le⟩ (hx.2.trans_lt hl).ne)
  have h₂ := quiet_primitive E ha h hf hN hi hb₁.le
    (fun x hx => hq x ⟨(ha'.trans he).le.trans hx.1,hx.2⟩ (he.trans_le hx.1).ne')
  have hu := wide_limit E h.large hl he hz ha₁ hb₁ h₁ h₂ hc
  exact ⟨hu,fun _ hε => offset_limit E hε (Eventually.of_forall fun n =>
    mul_lt_mul_of_pos_right (ha'.trans hb') (h.scale n)) hu⟩

assert_kernel_only SignedTurn.anchor_rotation
end TetraStereo.Engine.RingSaddle.Profile.Block
