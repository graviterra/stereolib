import TetraStereo.Engine.RingRotorSplitBiasNewContraction

/-! # Transfer to arbitrary reports uniformly close to the ideal law -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open scoped symmDiff
variable {δ ε : ℝ} {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    {W : (n : ℕ) → ℝ → Measure (RangeData × Y n)} [∀ n d, IsProbabilityMeasure (W n d)]

variable [IsProbabilityMeasure μ] {P : Process μ ℱ B}

def near (V U : (n : ℕ) → ℝ → Measure (Y n)) :=
  ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ d ∈ Icc (1:ℝ) 2,
    ∀ E : Set (Y n), MeasurableSet E → |(V n d).real E - (U n d).real E| ≤ e

theorem joint.near_reverse (hw : joint P W) (hr : reads W)
    {V : (n : ℕ) → ℝ → Measure (Y n)} [∀ n d, IsProbabilityMeasure (V n d)]
    (hn : near V (report W)) :
    Tendsto (fun n => deficiency (V n) P.curveLaw) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hs => Eventually.of_forall fun n =>
    lt_of_lt_of_le hs (bounds (V n) P.curveLaw).1,?_⟩
  intro e he
  filter_upwards [hw.simulate hr (show 0 < e/8 by positivity),hn _ (show 0 < e/4 by positivity)]
    with n hs h
  obtain ⟨_,K,hK,hk⟩ := hs
  refine lt_of_le_of_lt (Resolution.upper (e := e/4 + 4*(e/8)) ?_) (by linarith)
  refine ⟨by positivity,K,hK,fun d hd E hE => ?_⟩
  exact (abs_sub_le _ _ _).trans (add_le_add (contraction (h d hd) K hE) (hk d hd E hE))

variable {J : ℕ → Type} [∀ n, Fintype (J n)] {Q : (n : ℕ) → J n → Ioi (0:ℝ)}
  {r : ℕ → ℝ}

theorem noisy_equivalence (P : Process μ ℱ B) (hq : covers Q) (hr : Tendsto r atTop (𝓝 0))
    (V : (n : ℕ) → ℝ → Measure (J n → ℝ)) [∀ n d, IsProbabilityMeasure (V n d)]
    (hn : near V (fun n d => (panelLaw P (Q n) (r n) d).map Prod.snd)) :
    Tendsto (fun n => deficiency P.curveLaw (V n)) atTop (𝓝 0) ∧
      Tendsto (fun n => deficiency (V n) P.curveLaw) atTop (𝓝 0) := by
  refine ⟨?_,joint.near_reverse (P := P) (W := fun n => panelLaw P (Q n) (r n))
    (fun _ d _ => panel_fst _ _ _ d) (panel_reads P hq hr) hn⟩
  apply tendsto_order.mpr
  refine ⟨fun _ hs => Eventually.of_forall fun n =>
    lt_of_lt_of_le hs (bounds P.curveLaw (V n)).1,?_⟩
  intro e he
  filter_upwards [hn _ (half_pos he)] with n h
  refine lt_of_le_of_lt (Resolution.upper (e := e/2) ?_) (half_lt_self he)
  refine ⟨(half_pos he).le,sample (Q n) (r n),inferInstance,fun d hd E hE => ?_⟩
  rw [panel_exact,abs_sub_comm]
  exact h d hd E hE

assert_kernel_only joint.near_reverse
assert_kernel_only noisy_equivalence
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
