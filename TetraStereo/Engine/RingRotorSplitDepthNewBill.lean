import TetraStereo.Engine.RingRotorSplitDepthNewTrade

/-! # Lower bound for every online rule, including those without a finite mean -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

theorem Rule.atom (hv : Rule ℱ V) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | V ω = n} := by
  cases n with
  | zero => simpa only [Nat.le_zero] using hv 0
  | succ n =>
    have he : {ω | V ω = n+1} = {ω | V ω ≤ n+1} \ {ω | V ω ≤ n} := by
      ext; simp; omega
    rw [he]
    exact (hv _).diff (ℱ.mono (Nat.le_succ n) _ (hv n))

theorem Rule.meas (hv : Rule ℱ V) : Measurable V :=
  measurable_to_nat fun y => ℱ.le (V y) _ (hv.atom _)

def outlay (V : Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ := (min (V ω) n : ℕ)

theorem Rule.outlay_meas (hv : Rule ℱ V) (n : ℕ) : Measurable (outlay V n) :=
  (measurable_from_nat (f := fun i : ℕ => (i : ℝ))).comp (hv.meas.min (measurable_const (a := n)))

variable [IsProbabilityMeasure μ]

theorem Rule.outlay_int (hv : Rule ℱ V) (n : ℕ) : Integrable (outlay V n) μ := by
  apply Integrable.of_bound (hv.outlay_meas n).aestronglyMeasurable n
  exact Eventually.of_forall fun ω => by
    rw [outlay,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast min_le_right (V ω) n

theorem Online.bill (H : Online μ ℱ X K v) (hv : Rule ℱ V) (hr : 0 < r)
    {n : ℕ} (hn : 0 < n) {A : Set Ω} (ha : MeasurableSet A)
    (he : early X r V n ⊆ A) :
    r^2 ≤ (2*v + r^2/n) * (∫ ω, outlay V n ω ∂μ) + r^2 * μ.real A := by
  let f := fun ω => ∑ i ∈ Finset.range n, trade X v i (active X r V i) ω
  obtain ⟨hi,hz⟩ := H.centered_trades hv hr n
  have hj := (hv.outlay_int (μ := μ) n).const_mul (2*v + r^2/n)
  have hi' : Integrable (fun ω => f ω + (2*v+r^2/n)*outlay V n ω) μ := hi.add hj
  have hk : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const (1:ℝ)).indicator ha
  have hp : (∫ _ : Ω, r^2 ∂μ) ≤
      ∫ ω, f ω + (2*v+r^2/n)*outlay V n ω + r^2 * A.indicator (1 : Ω → ℝ) ω ∂μ := by
    apply integral_mono (integrable_const _) (hi'.add (hk.const_mul _))
    intro ω
    have h : prize X r (min (V ω) n) ω ≤ f ω + 2*v*outlay V n ω :=
      prize_bound X hr V H.nondegenerate n ω
    have h₀ : 0 ≤ prize X r (min (V ω) n) ω := by
      unfold prize energy
      split <;> positivity
    have hx : 0 ≤ A.indicator (1 : Ω → ℝ) ω := indicator_nonneg (fun _ _ => zero_le_one) _
    have hy : 0 ≤ outlay V n ω := Nat.cast_nonneg _
    have hw : r^2 ≤ prize X r (min (V ω) n) ω + r^2/n*outlay V n ω +
        r^2 * A.indicator (1 : Ω → ℝ) ω := by
      by_cases hm : V ω ≤ n
      · by_cases g : span X (V ω) ω < r
        · rw [indicator_of_mem (he (show ω ∈ early X r V n from ⟨hm,g⟩)),Pi.one_apply,mul_one]
          exact le_add_of_nonneg_left (by positivity)
        · rw [min_eq_left hm,prize,if_neg g]
          exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
      · rw [outlay,min_eq_right (le_of_not_ge hm),div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
        rw [min_eq_right (le_of_not_ge hm)] at h₀
        exact le_trans (le_add_of_nonneg_left h₀) (le_add_of_nonneg_right (by positivity))
    simp only [Pi.add_apply]
    linarith only [hw,h]
  rw [integral_const,probReal_univ,one_smul,integral_add hi' (hk.const_mul _),
    integral_add (show Integrable f μ from hi) hj,integral_const_mul,integral_const_mul,
    integral_indicator_one ha] at hp
  change (∫ ω, f ω ∂μ) = 0 at hz
  rwa [hz,zero_add] at hp

assert_kernel_only Online.bill
end TetraStereo.Engine.RingSaddle.Depth
