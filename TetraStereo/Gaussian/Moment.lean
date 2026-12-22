import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Persistence under arbitrary noise, concentration of replica mixtures,
and the sign of a weighted one-crossing integral. -/
open MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace GaussianNoise
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

/-- A is the response to the translated nonnegative cutoff test of index n.
Allow correlated errors: only one joint exponential moment is used. -/
theorem persistence {m C : ℝ} (neg : m < 0) (t : E → ℝ)
    (moment : Integrable (fun y => exp (t y)) μ) (A : ℕ → E → ℝ)
    (meas : ∀ n, AEStronglyMeasurable (A n) μ)
    (dom : ∀ n, ∀ᵐ y ∂μ, ‖A n y‖ ≤ C * exp (t y))
    (lim : ∀ᵐ y ∂μ, Tendsto (fun n => A n y) atTop (𝓝 (m * exp (t y)))) :
    Tendsto (fun n => ∫ y, A n y ∂μ) atTop (𝓝 (m * ∫ y, exp (t y) ∂μ)) ∧
    ∀ᶠ n in atTop, (∫ y, A n y ∂μ) < 0 := by
  have h := tendsto_integral_of_dominated_convergence (F := A)
    (f := fun y => m * exp (t y)) _ meas (moment.const_mul C) dom lim
  rw [integral_const_mul] at h
  exact ⟨h, h.eventually (gt_mem_nhds (mul_neg_of_neg_of_pos neg (integral_exp_pos moment)))⟩

/-- If translated cutoffs converge as above, no positive law represents
their averaged values, even on a tail of the test sequence. -/
theorem no_positive_law {X : Type*} [MeasurableSpace X] (A : ℕ → ℝ)
    (neg : ∀ᶠ n in atTop, A n < 0) (f : ℕ → X → ℝ) (hf : ∀ n x, 0 ≤ f n x) :
    ¬ ∃ ν : Measure X, ∀ᶠ n in atTop, A n = ∫ x, f n x ∂ν := by
  rintro ⟨ν, eq⟩
  obtain ⟨n, hn, he⟩ := (neg.and eq).exists
  rw [he] at hn
  exact hn.not_ge (integral_nonneg (hf n))

/-- The replica defect of one conditional probability. -/
theorem replica_identity (p : E → ℝ) (hp : Integrable p μ)
    (h2 : Integrable (fun x => p x ^ 2) μ) :
    (∫ x, p x ^ 2 ∂μ) - (∫ x, p x ∂μ)^2 =
    ∫ x, (p x - ∫ y, p y ∂μ)^2 ∂μ := by
  let a := ∫ x, p x ∂μ
  have eq : (fun x => (p x - a)^2) = fun x => p x^2 - 2*a*p x + a^2 := by
    ext x; ring
  change _ - a^2 = ∫ x, (p x - a)^2 ∂μ
  have hh : Integrable (fun x => p x^2 - 2*a*p x) μ := h2.sub (hp.const_mul (2*a))
  rw [eq, integral_add hh (integrable_const (a^2)),
    integral_sub h2 (hp.const_mul (2*a)), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  unfold a
  ring

/-- Countably many tests (e.g. rational rectangle probabilities)
separating the latent parameter suffice for a deterministic mixture. -/
theorem replica_rigidity {I V : Type*} [Countable I] (v : E → V) (p : I → V → ℝ)
    (sep : ∀ x y, (∀ i, p i x = p i y) → x = y)
    (hp : ∀ i, Integrable (fun x => p i (v x)) μ)
    (h2 : ∀ i, Integrable (fun x => p i (v x)^2) μ)
    (indep : ∀ i, (∫ x, p i (v x)^2 ∂μ) = (∫ x, p i (v x) ∂μ)^2) :
    ∃ c, ∀ᵐ x ∂μ, v x = c := by
  have each (i : I) : ∀ᵐ x ∂μ, p i (v x) = ∫ y, p i (v y) ∂μ := by
    let a := ∫ y, p i (v y) ∂μ
    have h := replica_identity _ (hp i) (h2 i)
    rw [indep i, sub_self] at h
    have hi : Integrable (fun x => (p i (v x) - a)^2) μ := by
      convert ((h2 i).sub ((hp i).const_mul (2*a))).add (integrable_const (a^2)) using 1
      ext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have e := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).mp h.symm
    filter_upwards [e] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have all := ae_all_iff.mpr each
  obtain ⟨x, hx⟩ := all.exists
  refine ⟨v x, ?_⟩
  filter_upwards [all] with y hy
  exact sep _ _ fun i => (hy i).trans (hx i).symm

#print axioms persistence
#print axioms no_positive_law
#print axioms replica_identity
#print axioms replica_rigidity
end GaussianNoise
