import TetraStereo.Engine.RingRotorSplitRetroEstimate

/-! # Cut off at the first range, online certificate, or deterministic cap -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

def window (X : ℕ → Ω → ℝ) (V : Ω → ℕ) (r : ℝ) (N : ℕ) (ω : Ω) : ℕ :=
  Nat.find (show ∃ n, V ω ≤ n ∨ r ≤ span X n ω ∨ N ≤ n from ⟨N,Or.inr (Or.inr le_rfl)⟩)

variable {N : ℕ}

omit [MeasurableSpace Ω] in
theorem window_spec (X : ℕ → Ω → ℝ) (V : Ω → ℕ) (r : ℝ) (N : ℕ) (ω : Ω) :
    V ω ≤ window X V r N ω ∨ r ≤ span X (window X V r N ω) ω ∨ N ≤ window X V r N ω :=
  Nat.find_spec (show ∃ n, V ω ≤ n ∨ r ≤ span X n ω ∨ N ≤ n from ⟨N,Or.inr (Or.inr le_rfl)⟩)

omit [MeasurableSpace Ω] in
theorem window_iff {n : ℕ} {ω : Ω} :
    window X V r N ω ≤ n ↔ V ω ≤ n ∨ r ≤ span X n ω ∨ N ≤ n := by
  refine ⟨fun h => ?_,fun h => Nat.find_min' _ h⟩
  rcases window_spec X V r N ω with e|e|e
  · exact Or.inl (e.trans h)
  · exact Or.inr (Or.inl (e.trans (span_mono ω h)))
  · exact Or.inr (Or.inr (e.trans h))

omit [MeasurableSpace Ω] in
theorem window_cap (X : ℕ → Ω → ℝ) (V : Ω → ℕ) (r : ℝ) (N : ℕ) (ω : Ω) :
    window X V r N ω ≤ V ω ∧ window X V r N ω ≤ N :=
  ⟨window_iff.mpr (Or.inl le_rfl),window_iff.mpr (Or.inr (Or.inr le_rfl))⟩

omit [MeasurableSpace Ω] in
theorem window_before {n : ℕ} {ω : Ω} (h : n < window X V r N ω) : span X n ω < r :=
  lt_of_not_ge fun e => h.not_ge (window_iff.mpr (Or.inr (Or.inl e)))

theorem Online.window_rule (H : Online μ ℱ X K v) (hv : Rule ℱ V) (r : ℝ) (N : ℕ) :
    Rule ℱ (window X V r N) := by
  intro n
  simp only [window_iff]
  exact (hv n).union ((measurableSet_le measurable_const (H.span_seen _)).union
    (measurableSet_le (measurable_const (a := N)) (measurable_const (a := n))))

theorem Rule.count_meas (h : Rule ℱ V) :
    Measurable (fun ω => (V ω : ℝ)) :=
  (measurable_from_nat (f := fun i : ℕ => (i:ℝ))).comp h.meas

def fee (μ : Measure Ω) (V : Ω → ℕ) := ∫ ω, (V ω : ℝ) ∂μ

variable [IsProbabilityMeasure μ]

theorem Rule.count_int (h : Rule ℱ V) (hn : ∀ ω, V ω ≤ N) :
    Integrable (fun ω => (V ω : ℝ)) μ := by
  apply Integrable.of_bound h.count_meas.aestronglyMeasurable (N:ℝ)
  exact Eventually.of_forall fun ω => by
    rw [norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (hn ω)

theorem early_window (X : ℕ → Ω → ℝ) (hv : Rule ℱ V)
    (hi : Integrable (fun ω => (V ω : ℝ)) μ)
    (r : ℝ) (hN : 0 < N) {M : ℕ} (hb : N ≤ M) :
    μ.real (early X r (window X V r N) N) ≤ μ.real (early X r V M) + fee μ V / N := by
  let A := {ω | N ≤ V ω}
  have h : early X r (window X V r N) N ⊆ early X r V M ∪ A := by
    rintro ω ⟨hn,hh⟩
    rcases window_spec X V r N ω with hv'|hs|h
    · exact Or.inl ⟨hv'.trans (hn.trans hb),(span_mono ω hv').trans_lt hh⟩
    · exact False.elim (hh.not_ge hs)
    · exact Or.inr (h.trans (window_cap X V r N ω).1)
  have ha : MeasurableSet A := measurableSet_le measurable_const hv.meas
  refine (measureReal_mono h (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  have he : (∫ ω in A, (N:ℝ) ∂μ) ≤ (∫ ω, (V ω:ℝ) ∂μ) := by
    rw [← integral_indicator ha]
    apply integral_mono ((integrable_const _).indicator ha) hi
    intro ω
    by_cases hw : ω ∈ A
    · rw [indicator_of_mem hw]; exact Nat.cast_le.mpr hw
    · rw [indicator_of_notMem hw]; positivity
  rw [setIntegral_const,smul_eq_mul] at he
  exact (le_div_iff₀ (by positivity)).mpr he

theorem Online.window_bill (H : Online μ ℱ X K v) (hv : Rule ℱ V) (hr : 0 < r)
    (hN : 0 < N) :
    let W := window X V r N
    r^2 ≤ (2*v+r^2/N)*fee μ W + r^2 * μ.real (early X r W N) := by
  let W := window X V r N
  let A := early X r W N
  have hb := H.bill (H.window_rule hv r N) hr hN (measurableSet_toMeasurable μ A)
    (subset_toMeasurable μ A)
  have he : outlay W N = fun ω => (W ω : ℝ) := by
    funext ω; rw [outlay,min_eq_left (window_cap X V r N ω).2]
  rw [he,show μ.real (toMeasurable μ A) = μ.real A by simp [measureReal_def]] at hb
  exact hb

assert_kernel_only early_window
assert_kernel_only Online.window_bill

end TetraStereo.Engine.RingSaddle.Depth
