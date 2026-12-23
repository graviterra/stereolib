import TetraStereo.Engine.RingRotorSplitBiasNewRLimit

/-! # Uniform switch approximation for varying clocks on arbitrary coupled score spaces -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Spectral Spectral.Experiment Response.Clock
variable {L C : ℕ → ℝ} {l r z d : ℝ}

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : (n:ℕ) → Measure (Ω n)}
    (E : (n:ℕ) → ScoreCurve (μ n)) {up : Bool}
    {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ} {f : ℝ → ℝ}
    {α v U W T a b c p q : ℝ}

/-- The approximation holds simultaneously at all points in an entire
growing interval. Each row is a single score process on its own noise
space. No joint assumptions on the rows are needed. -/
theorem SwitchTable.uniform_crossing (ht : SwitchTable up a b c p q r z)
    (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) (ha : 0 < α)
    (hu : 0 < U) (hw : U < W) (hk : W < T)
    (hx : Records f 0 U a p) (hy : Records f U W b q) (hr : Records f W T c r)
    (hi : ∀ᶠ n in atTop, (E n).K = tail ha (S n) 0 (N n)) :
    ∃ l e : ℝ, l < z ∧ z < e ∧
      ∃ C : ℕ → ℝ, Tendsto (fun n => C n/L n) atTop (𝓝 z) ∧
        Tendsto (fun n => ∫⁻ ω, Uniform.worst ((E n).error (l*L n) (e*L n) (C n))
          (l*L n) (e*L n) ω ∂μ n) atTop (𝓝 0) := by
  obtain ⟨l,e,hl,he,d,hd,hp⟩ := ht.path h hf hN ha.le hu hw hk hx hy hr
  let P := switchPatch up (cut L v U) (cut L v W) (cut L v T) l e L
  let C := fun n => (P n).center α (S n)
  have x := hx.rates h hf le_rfl hu ha.le
  rw [cut_zero] at x
  have hz := ht.center x (hy.rates h hf hu.le hw ha.le) (cut L v T) l e
  have hv := (hp 1 one_pos).mono fun n hn => hn.1
  let D := fun n => exp (-d*L n)^4
  have ht' : Tendsto D atTop (𝓝 0) := by simpa [D] using (decay hd h.large).pow 4
  have hm : ∀ᶠ n in atTop, Matches (E n).K up (C n)
      ((P n).level α (S n)) (l*L n) (e*L n) (D n) := by
    filter_upwards [hv,hi,ht'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hk' hh
    rw [hk']
    intro y hy
    exact hn.matching ha (h.start n) hh.le y ⟨hy.1,hy.2.trans (le_add_of_nonneg_right (by norm_num))⟩
  exact ⟨l,e,hl,he,C,hz,uniform_error_limit E hd h.large hl he hz hm⟩

assert_kernel_only SwitchTable.uniform_crossing
end TetraStereo.Engine.RingSaddle.Profile.Block
