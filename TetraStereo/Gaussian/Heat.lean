import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace GaussianNoise.Heat

/-! Sections 8–9. The distributional differentiation and Gaussian asymptotic
estimates are inputs. The comparison measures below are ordinary measures.
We allow any measurable family of test events, in particular upper orthants. -/

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℝ}

/-- The numerical estimate in §8, summed over all nonempty subsets. -/
theorem relative_bound {m : ℕ} {ℓ s : ℝ} (hm : 0 < m) (hs : 0 < s) (hl : 0 ≤ ℓ)
    (h : ℓ ≤ 1 / (32 * m * s)) :
    (∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
      2 * (8 * ℓ * s) ^ A.card) ≤ (2 : ℝ) / 3 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * m * s)).mp h
  let a := 8 * ℓ * s
  have ha : (m : ℝ) * a ≤ 1 / 4 := by unfold a; linarith
  have he : (1 + a)^m ≤ 4 / 3 := calc
    _ ≤ (exp a)^m := by
      apply pow_le_pow_left₀ (by unfold a; positivity)
      rw [add_comm]; exact add_one_le_exp a
    _ = exp (m * a) := (exp_nat_mul a m).symm
    _ ≤ exp (1 / 4) := exp_le_exp.mpr ha
    _ ≤ 4 / 3 := by
      have := exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
      linarith
  have hsum := Finset.prod_one_add (f := fun _ : Fin m => a) Finset.univ
  rw [← Finset.sum_erase_add _ _ (by simp : (∅ : Finset (Fin m)) ∈ Finset.univ.powerset)] at hsum
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_empty,
    pow_zero] at hsum
  rw [← Finset.mul_sum]
  change 2 * (∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅, a ^ A.card) ≤ _
  linarith

/-- Construct the law once the convolution expansion, event integrals and
mass are justified. The pointwise bounds need only hold almost everywhere. -/
theorem broad_law {m : ℕ} {ℓ s : ℝ} (hm : 0 < m) (hs : 0 < s) (hl : 0 ≤ ℓ)
    (h : ℓ ≤ 1 / (32 * m * s)) (K : E → ℝ) (term : Finset (Fin m) → E → ℝ)
    (hf : Integrable f μ) (mass : ∫ x, f x ∂μ = 1)
    (hexp : ∀ᵐ x ∂μ, 0 < K x ∧
      f x = K x + ∑ A ∈ Finset.univ.powerset.erase ∅, term A x ∧
      ∀ A ≠ ∅, |term A x| ≤ K x * (2 * (8 * ℓ * s) ^ A.card)) :
    (∀ᵐ x ∂μ, 0 < f x) ∧
    IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) ∧
    ∀ S, MeasurableSet S →
      (μ.withDensity fun x => ENNReal.ofReal (f x)).real S = ∫ x in S, f x ∂μ := by
  have hp : ∀ᵐ x ∂μ, 0 < f x := by
    filter_upwards [hexp] with x hx
    obtain ⟨hK, hx', hb⟩ := hx
    have hab := (Finset.abs_sum_le_sum_abs (fun A => term A x)
        (Finset.univ.powerset.erase ∅)).trans
      (Finset.sum_le_sum fun A hA => hb A (Finset.mem_erase.mp hA).1)
    rw [← Finset.mul_sum] at hab
    have hh := hab.trans (mul_le_mul_of_nonneg_left (relative_bound hm hs hl h) hK.le)
    linarith [(abs_le.mp hh).1]
  have hn : 0 ≤ᵐ[μ] f := hp.mono fun _ hh => hh.le
  refine ⟨hp, ⟨?_⟩, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hf hn, mass, ENNReal.ofReal_one]
  · intro S hS
    have hn' := ae_restrict_of_ae (s := S) hn
    rw [Measure.real, withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal
      hf.integrableOn hn', ENNReal.toReal_ofReal (integral_nonneg_of_ae hn')]

def negMass (μ : Measure E) (f : E → ℝ) : ℝ := ∫ x, max (-f x) 0 ∂μ

/-- The infimum of the uniform error budgets attained by ordinary laws. -/
def budgets (μ : Measure E) (f : E → ℝ) (tests : Set (Set E)) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ ν : Measure E, IsProbabilityMeasure ν ∧
    ∀ S ∈ tests, |(∫ x in S, f x ∂μ) - ν.real S| ≤ b}

def error (μ : Measure E) (f : E → ℝ) (tests : Set (Set E)) := sInf (budgets μ f tests)

variable {tests : Set (Set E)}

/-- Normalizing the positive part has uniform error at most the negative mass
on every measurable event, with no continuity assumption on its boundary. -/
theorem normalize (hf : Integrable f μ) (mass : ∫ x, f x ∂μ = 1)
    (ht : ∀ S ∈ tests, MeasurableSet S) : negMass μ f ∈ budgets μ f tests := by
  let p := fun x => max (f x) 0
  let n := fun x => max (-f x) 0
  let N := negMass μ f
  have pn : 0 ≤ᵐ[μ] p := Eventually.of_forall fun _ => le_max_right _ _
  have nn : 0 ≤ᵐ[μ] n := Eventually.of_forall fun _ => le_max_right _ _
  have hi : Integrable p μ := hf.pos_part
  have hj : Integrable n μ := hf.neg.pos_part
  have hN : 0 ≤ N := integral_nonneg_of_ae nn
  have hsplit : ∀ S : Set E, (∫ x in S, f x ∂μ) =
      (∫ x in S, p x ∂μ) - (∫ x in S, n x ∂μ) := by
    intro S
    rw [← integral_sub hi.integrableOn hj.integrableOn]
    apply integral_congr_ae
    filter_upwards with x
    change f x = max (f x) 0 - max (-f x) 0
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hp : (∫ x, p x ∂μ) = 1 + N := by
    have := hsplit univ
    simp only [setIntegral_univ, mass] at this
    change _ = 1 + ∫ x, n x ∂μ
    linarith
  let g := fun x => p x / (1 + N)
  have hg : Integrable g μ := hi.div_const _
  have gn : 0 ≤ᵐ[μ] g := pn.mono fun _ hx => div_nonneg hx (by positivity)
  have hs : ∀ S, MeasurableSet S →
      (μ.withDensity fun x => ENNReal.ofReal (g x)) S =
      ENNReal.ofReal ((∫ x in S, p x ∂μ) / (1 + N)) := by
    intro S hS
    rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal
        hg.integrableOn (ae_restrict_of_ae gn)]
    unfold g
    rw [integral_div]
  refine ⟨hN, μ.withDensity fun x => ENNReal.ofReal (g x), ⟨?_⟩, ?_⟩
  · rw [hs univ MeasurableSet.univ, setIntegral_univ, hp, div_self (by positivity),
        ENNReal.ofReal_one]
  · intro S hS
    have hp0 := integral_nonneg_of_ae (ae_restrict_of_ae (s := S) pn)
    have hn0 := integral_nonneg_of_ae (ae_restrict_of_ae (s := S) nn)
    have hp1 := (setIntegral_le_integral (s := S) hi pn).trans hp.le
    have hn1 : (∫ x in S, n x ∂μ) ≤ N := setIntegral_le_integral hj nn
    rw [hsplit, Measure.real, hs S (ht S hS), ENNReal.toReal_ofReal (div_nonneg hp0 (by positivity))]
    change |_| ≤ N
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_left hp1 hN,
      mul_le_mul_of_nonneg_left hn1 hN]

/-- A box cut out by m differences. In the upper orthant application the
next difference takes the part below a coordinate's upper endpoint. -/
inductive Box (tests : Set (Set E)) : ℕ → Set E → Prop
  | base {S} : S ∈ tests → Box tests 0 S
  | cut {m : ℕ} {S T} : Box tests m S → Box tests m T → T ⊆ S → Box tests (m+1) (S \ T)

theorem corners {m : ℕ} {S : Set E} (hb : Box tests m S)
    (ht : ∀ S ∈ tests, MeasurableSet S) (hf : Integrable f μ)
    {ν : Measure E} [IsProbabilityMeasure ν] {b : ℝ}
    (hu : ∀ T ∈ tests, |(∫ x in T, f x ∂μ) - ν.real T| ≤ b) :
    MeasurableSet S ∧ |(∫ x in S, f x ∂μ) - ν.real S| ≤ 2^m * b := by
  induction hb with
  | base h => exact ⟨ht _ h, by simpa using hu _ h⟩
  | cut _ _ hsub hS hT =>
    refine ⟨hS.1.diff hT.1, ?_⟩
    rw [integral_diff hT.1 hf.integrableOn hsub, measureReal_diff hsub hT.1, pow_succ]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hS.2).1, (abs_le.mp hS.2).2,
      (abs_le.mp hT.2).1, (abs_le.mp hT.2).2]

#print axioms relative_bound
#print axioms broad_law
#print axioms normalize
#print axioms corners

/-- Translate a positive kernel under the paper's logarithmic Lipschitz bound. -/
theorem log_translate {k : ℝ → ℝ} {ℓ : ℝ} (hk : ∀ x, 0 < k x)
    (hl : ∀ x y, |log (k x) - log (k y)| ≤ ℓ * |x-y|) (x y : ℝ) :
    k (x - y) ≤ k x * exp (ℓ * |y|) := by
  have h := (abs_le.mp (hl (x - y) x)).2
  rw [show x - y - x = -y by ring, abs_neg] at h
  have h' := exp_le_exp.mpr (show log (k (x-y)) ≤ log (k x) + ℓ * |y| by linarith)
  rwa [exp_add, exp_log (hk _), exp_log (hk _)] at h'

def laplace (b x : ℝ) := exp (-|x| / b) / (2 * b)

/-- Laplace's logarithm has the required global Lipschitz constant. -/
theorem laplace_log {b : ℝ} (hb : 0 < b) (x y : ℝ) :
    |log (laplace b x) - log (laplace b y)| ≤ 1 / b * |x - y| := by
  unfold laplace
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_exp, log_exp, sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hb,
    neg_sub_neg, one_div, inv_mul_eq_div]
  have h := abs_abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at h
  exact div_le_div_of_nonneg_right h hb.le

/-- The one-dimensional integral estimate once a bound for the ordinary
Gaussian integral is available. The factor 15/4 can be used for 2√π. -/
theorem tilted_integral {s ℓ : ℝ} (hs : 0 < s) (hl : 0 ≤ ℓ) (h : ℓ * s ≤ 1/32)
    (ν : Measure ℝ)
    (hi : Integrable (fun y : ℝ => exp (-(y^2 / (4*s^2)))) ν)
    (hg : (∫ y, exp (-(y^2 / (4*s^2))) ∂ν) ≤ 15/4*s) :
    (∫ y, exp (-(y^2 / (2*s^2)) + ℓ * |y|) ∂ν) ≤ 4*s := by
  let g (y : ℝ) := exp (-(y^2 / (4*s^2))) * exp ((ℓ*s)^2)
  let q (y : ℝ) := exp (-(y^2 / (2*s^2)) + ℓ * |y|)
  have hm (y : ℝ) : q y ≤ g y := by
    unfold q g
    rw [← exp_add, exp_le_exp]
    have hh := sq_nonneg (|y| - 2*ℓ*s^2)
    rw [sub_sq, sq_abs] at hh
    field_simp
    linarith
  have hi' : Integrable g ν := hi.mul_const _
  have hq : Integrable q ν := by
    refine hi'.mono' (by unfold q; fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hm y
  refine (integral_mono hq hi' hm).trans ?_
  have hh : (ℓ*s)^2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    linarith
  have he : exp ((ℓ*s)^2) ≤ 16 / 15 := by
    refine (exp_le_exp.mpr hh).trans ?_
    linarith [exp_bound_div_one_sub_of_interval (x := 1/16) (by norm_num) (by norm_num)]
  unfold g
  rw [integral_mul_const]
  exact (mul_le_mul hg he (exp_pos _).le (by positivity)).trans (by linarith)

#print axioms log_translate
#print axioms laplace_log
#print axioms tilted_integral

/-- The Laplace sufficient threshold, with the weak derivative expansion,
its factored integral estimate, total mass and orthant identification as
inputs. Only an upper bound on the scalar Gaussian integral is used. -/
theorem laplace_recovery {m : ℕ} {b s : ℝ} (hm : 0 < m) (hs : 0 < s)
    (hb : 32 * m * s ≤ b)
    (μ : Measure (Fin m → ℝ)) (f : (Fin m → ℝ) → ℝ)
    (term : Finset (Fin m) → (Fin m → ℝ) → ℝ)
    (mass : ∫ x, f x ∂μ = 1)
    (hi : Integrable (fun y : ℝ => exp (-(y^2 / (4*s^2)))))
    (hg : (∫ y : ℝ, exp (-(y^2 / (4*s^2)))) ≤ 15/4*s)
    (expansion : ∀ᵐ x ∂μ, f x = (∏ i, laplace b (x i)) +
      ∑ A ∈ Finset.univ.powerset.erase ∅, term A x)
    (bound : ∀ ℓ : ℝ, 0 ≤ ℓ → (∀ x y, laplace b (x-y) ≤ laplace b x * exp (ℓ * |y|)) →
      ∀ᵐ x ∂μ, ∀ A ≠ ∅, |term A x| ≤ (∏ i, laplace b (x i)) *
        (2^(A.card+1) * (ℓ * ∫ y : ℝ, exp (-(y^2 / (2*s^2)) + ℓ * |y|))^A.card))
    (R : (Fin m → ℝ) → ℝ)
    (hR : ∀ a, R a = ∫ x in Ici a, f x ∂μ) :
    (∀ᵐ x ∂μ, 0 < f x) ∧
    ∃ ν : Measure (Fin m → ℝ), IsProbabilityMeasure ν ∧ ∀ a, R a = ν.real (Ici a) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hms : 0 < 32 * (m : ℝ) * s := by positivity
  have hb' := hms.trans_le hb
  let ℓ := 1 / b
  have hl : 0 ≤ ℓ := by unfold ℓ; positivity
  have hl' : ℓ ≤ 1 / (32 * m * s) := one_div_le_one_div_of_le hms hb
  have hls : ℓ * s ≤ 1 / 32 := by
    unfold ℓ
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hb' (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hm' hs.le]
  have hk (x : ℝ) : 0 < laplace b x := by unfold laplace; positivity
  have hlim := bound ℓ hl (log_translate hk (laplace_log hb'))
  let I := ∫ y : ℝ, exp (-(y^2 / (2*s^2)) + ℓ * |y|)
  have hI : I ≤ 4*s := tilted_integral hs hl hls volume hi hg
  have hI' : 0 ≤ I := integral_nonneg fun _ => (exp_pos _).le
  have hf : Integrable f μ := by
    by_contra h
    rw [integral_undef h] at mass
    exact zero_ne_one mass
  have hterm (n : ℕ) : 2^(n+1) * (ℓ * I)^n ≤ 2 * (8 * ℓ * s)^n := by
    rw [pow_succ', mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hI hl]) n
  have h := broad_law hm hs hl hl' (fun x => ∏ i, laplace b (x i)) term hf mass
    (by
      filter_upwards [expansion,hlim] with x hx h
      have hp := Finset.prod_pos (s := Finset.univ) (f := fun i => laplace b (x i)) (fun i _ => hk _)
      exact ⟨hp,hx,fun A hA => (h A hA).trans (mul_le_mul_of_nonneg_left (hterm _) hp.le)⟩)
  exact ⟨h.1, _, h.2.1, fun a => (hR a).trans (h.2.2 (Ici a) measurableSet_Ici).symm⟩

#print axioms laplace_recovery
end GaussianNoise.Heat
