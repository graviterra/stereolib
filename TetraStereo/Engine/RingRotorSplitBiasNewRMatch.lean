import TetraStereo.Engine.RingRotorSplitBiasNewRNumbered

/-! # All fitted zeros assigned with their actual offsets -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

/-- One actual zero per opposite pair and no unassigned zero. Every
selected zero is within ε of the indicated log ratio from its own
signed response center. -/
def positioned {M : Option ℕ} (E : ScoreCurve (source M)) (b d : ℝ) (a : Fin (k+1) → ℝ)
    (x : ℝ) (R : Fin k → ℝ) (ε : ℝ) (ω : Bath) :=
  let l := leftProbes a x
  let r := rightProbes a x
  let A := E.opposite l r ω
  ∃ p : Fin k → ℝ,
    (∀ i ∈ A, p i ∈ Ioo (l i) (r i) ∧ E.Z (p i) ω = 0 ∧
      |p i-R i-Real.log (|E.Z (l i) ω / E.Z (r i) ω|)| < ε) ∧
    Set.InjOn p A ∧
    ∀ y ∈ Ioo (b*x) (d*x), E.Z y ω = 0 → ∃ i ∈ A, p i = y

theorem position_bound {M : Option ℕ} (E : ScoreCurve (source M)) (b d : ℝ)
    (a : Fin (k+1) → ℝ) (x : ℝ) (R : Fin k → ℝ) (ε : ℝ) :
    (source M).real {ω | ¬ positioned E b d a x R ε ω} ≤
      (source M).real {ω | ¬ E.covered (b*x) (d*x) (leftProbes a x) (rightProbes a x) ω} +
      ∑ i, (source M).real (E.bad (leftProbes a x i) (rightProbes a x i) (R i) ε) := by
  let D := fun i => E.bad (leftProbes a x i) (rightProbes a x i) (R i) ε
  let G := {ω | ¬ E.covered (b*x) (d*x) (leftProbes a x) (rightProbes a x) ω}
  refine (measureReal_mono (s₂ := G ∪ ⋃ i, D i) ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_iUnion_fintype_le D)))
  intro ω hw
  by_cases hG : ω ∈ G
  · exact Or.inl hG
  have hg : E.covered (b*x) (d*x) (leftProbes a x) (rightProbes a x) ω := not_not.mp hG
  obtain ⟨p,hp,hj,hu⟩ := hg
  right
  by_contra hD
  refine hw ⟨p,?_,hj,hu⟩
  intro i hi
  obtain ⟨hl,he⟩ := hp i hi
  refine ⟨hl,he,?_⟩
  by_contra h
  exact hD (mem_iUnion.mpr ⟨i,p i,Ioo_subset_Icc_self hl,he,fun h' => h h'.2⟩)

variable {R : ℕ → Fin (marks f b d).1 → ℝ}

theorem Centers.shared (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (H : Centers ha S N L f b d R) :
    let p := panelSites f b d
    Tendsto (fun n => ∑ i, (actual ha (S n) (hn n)).risk
      (leftProbes p (L n) i) (rightProbes p (L n) i) (R n i)) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (source (N n)).real {ω | ¬ positioned
      (actual ha (S n) (hn n)) b d p (L n) (R n) ε ω}) atTop (𝓝 0) := by
  have hc (i) := H.window ha hn h hf hN hd hs i
  constructor
  · simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ fun i _ => (hc i).1
  intro ε he
  let p := panelSites f b d
  have hu (i) : Tendsto (fun n => (source (N n)).real ((actual ha (S n) (hn n)).bad
      (leftProbes p (L n) i) (rightProbes p (L n) i) (R n i) ε)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((hc i).2 ε he)
  have ht := ((numbered_partition hd hs).capture ha hn h hf hN hd hs).add
    (tendsto_finset_sum Finset.univ fun i _ => hu i)
  simp only [Finset.sum_const_zero,add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => measureReal_nonneg) (fun n => position_bound (actual ha (S n) (hn n)) b d p _ _ _)

assert_kernel_only position_bound
assert_kernel_only Centers.shared
end TetraStereo.Engine.RingSaddle.Vary.Anchor
