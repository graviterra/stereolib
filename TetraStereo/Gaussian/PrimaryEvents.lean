import TetraStereo.Gaussian.PrimaryLaw
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Graviterra — constructing the local primary laws

Start with the normalized law of the operator restricted to each event.
The unnormalized kernel ranks are measures dominated by the event measure.
Radon–Nikodym differentiation and countability produce one common version
satisfying all the law inequalities simultaneously, even on the exceptional
set, where we choose the law on the empty event. The version is unique a.e.
-/

noncomputable section
namespace Graviterra.Primary
open MeasureTheory Filter
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

structure Events (μ : Measure X) (ι : Type*) where
  restricted : Set X → Law ι
  kernel : ι → ℕ → Measure X
  dominated : ∀ p k, kernel p k ≤ μ
  value : ∀ s, MeasurableSet s → ∀ p k, (kernel p k).real s =
    μ.real s * ((restricted s).primary p).w k

/-- A measurable family of laws, measured in the original kernel coordinates. -/
structure Family (X ι : Type*) [MeasurableSpace X] where
  atPoint : X → Law ι
  meas : ∀ p k, Measurable (fun x => ((atPoint x).primary p).w k)

namespace Events
variable (E : Events μ ι) [IsFiniteMeasure μ]

def raw (p : ι) (k : ℕ) (x : X) : ℝ := ((E.kernel p k).rnDeriv μ x).toReal

omit [IsFiniteMeasure μ] in
theorem measurable (p : ι) (k : ℕ) : Measurable (E.raw p k) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem integrable (p : ι) (k : ℕ) : Integrable (E.raw p k) μ := by
  haveI := isFiniteMeasure_of_le μ (E.dominated p k)
  exact integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top _ _).ne

theorem eval (p : ι) (k : ℕ) {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, E.raw p k x ∂μ = μ.real s * ((E.restricted s).primary p).w k := by
  haveI := isFiniteMeasure_of_le μ (E.dominated p k)
  exact (Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le
    (E.dominated p k)) s).trans (E.value _ hs _ _)

theorem zero (p : ι) : ∀ᵐ x ∂μ, E.raw p 0 x = 0 := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ (fun _ => (0:ℝ))
    (E.integrable p 0) (integrable_zero X ℝ μ)
  intro s hs _
  rw [E.eval _ _ hs, Profile.zero, mul_zero, integral_zero]

theorem mono (p : ι) (k : ℕ) : E.raw p k ≤ᵐ[μ] E.raw p (k+1) := by
  apply ae_le_of_forall_setIntegral_le (E.integrable p k) (E.integrable p (k+1))
  intro s hs _
  rw [E.eval _ _ hs, E.eval _ _ hs]
  exact mul_le_mul_of_nonneg_left (((E.restricted s).primary p).mono k.le_succ)
    measureReal_nonneg

theorem concave (p : ι) (k : ℕ) :
    ∀ᵐ x ∂μ, E.raw p (k+2) x - E.raw p (k+1) x ≤ E.raw p (k+1) x - E.raw p k x := by
  apply ae_le_of_forall_setIntegral_le
    ((E.integrable p (k+2)).sub (E.integrable p (k+1)))
    ((E.integrable p (k+1)).sub (E.integrable p k))
  intro s hs _
  rw [integral_sub' (E.integrable p (k+2)).integrableOn (E.integrable p (k+1)).integrableOn,
      integral_sub' (E.integrable p (k+1)).integrableOn (E.integrable p k).integrableOn,
      E.eval _ _ hs, E.eval _ _ hs, E.eval _ _ hs, ← mul_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (((E.restricted s).primary p).concave k) measureReal_nonneg

theorem direct (t : Finset ι) (k : ℕ) : ∀ᵐ x ∂μ, ∑ p ∈ t, E.raw p k x ≤ 1 := by
  apply ae_le_of_forall_setIntegral_le
    (integrable_finset_sum t (fun p _ => E.integrable p k)) (integrable_const (1:ℝ))
  intro s hs _
  rw [integral_finset_sum t (fun p _ => (E.integrable p k).integrableOn),
    setIntegral_const, smul_eq_mul]
  simp_rw [E.eval _ _ hs]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((E.restricted s).direct t k) measureReal_nonneg

structure Good (x : X) : Prop where
  zero : ∀ p, E.raw p 0 x = 0
  mono : ∀ p k, E.raw p k x ≤ E.raw p (k+1) x
  concave : ∀ p k, E.raw p (k+2) x - E.raw p (k+1) x ≤ E.raw p (k+1) x - E.raw p k x
  direct : ∀ t : Finset ι, ∀ k, ∑ p ∈ t, E.raw p k x ≤ 1

theorem good [Countable ι] : ∀ᵐ x ∂μ, E.Good x := by
  have z := ae_all_iff.mpr E.zero
  have m := ae_all_iff.mpr (fun p => ae_all_iff.mpr (E.mono p))
  have c := ae_all_iff.mpr (fun p => ae_all_iff.mpr (E.concave p))
  have d := ae_all_iff.mpr (fun t => ae_all_iff.mpr (E.direct t))
  exact (((z.and m).and c).and d).mono
    (fun _ h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)

def goodLaw (x : X) (h : E.Good x) : Law ι where
  primary p :=
    { w := fun k => E.raw p k x
      zero := h.zero p
      mono := monotone_nat_of_le_succ (h.mono p)
      concave := h.concave p
      bound := fun k => by simpa only [Finset.sum_singleton] using h.direct {p} k }
  direct := h.direct

def bad : Set X := toMeasurable μ {x | ¬E.Good x}

omit [IsFiniteMeasure μ] in
theorem outside {x : X} (h : x ∉ E.bad) : E.Good x :=
  Classical.byContradiction fun a => h (subset_toMeasurable μ {x | ¬E.Good x} a)

open Classical in
def law (x : X) : Law ι :=
  if h : x ∈ E.bad then E.restricted ∅ else E.goodLaw x (E.outside h)

def family : Family X ι where
  atPoint := E.law
  meas p k := by
    classical
    have hs : MeasurableSet E.bad := measurableSet_toMeasurable μ _
    have e : (fun x => ((E.law x).primary p).w k) =
        fun x => if x ∈ E.bad then ((E.restricted ∅).primary p).w k else E.raw p k x := by
      funext x
      by_cases h : x ∈ E.bad
      · simp only [law, dif_pos h, if_pos h]
      simp only [law, dif_neg h, if_neg h, goodLaw]
    rw [e]
    exact Measurable.ite hs measurable_const (E.measurable p k)

variable [Countable ι]

theorem ae_kernel (p : ι) (k : ℕ) :
    (fun x => ((E.family.atPoint x).primary p).w k) =ᵐ[μ] E.raw p k := by
  have h : ∀ᵐ x ∂μ, x ∉ E.bad := by
    rw [ae_iff]
    simp only [not_not, Set.setOf_mem_eq, bad, measure_toMeasurable]
    exact ae_iff.mp E.good
  apply h.mono
  intro x hx
  simp only [family, law, dif_neg hx, goodLaw]

def Represents (F : Family X ι) : Prop :=
  ∀ s, MeasurableSet s → ∀ p k,
    (∫ x in s, ((F.atPoint x).primary p).w k ∂μ) =
      μ.real s * ((E.restricted s).primary p).w k

theorem represents : E.Represents E.family := by
  intro s hs p k
  exact (integral_congr_ae (ae_restrict_of_ae (E.ae_kernel p k))).trans (E.eval _ _ hs)

theorem unique {F : Family X ι} (h : E.Represents F) : F.atPoint =ᵐ[μ] E.family.atPoint := by
  have comp (p : ι) (k : ℕ) : ∀ᵐ x ∂μ,
      ((F.atPoint x).primary p).w k = ((E.family.atPoint x).primary p).w k := by
    have int (G : Family X ι) : Integrable (fun x => ((G.atPoint x).primary p).w k) μ := by
      apply (integrable_const (1:ℝ)).mono' (G.meas p k).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (((G.atPoint x).primary p).nonneg k)]
        exact ((G.atPoint x).primary p).bound k
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (int F) (int E.family)
    intro s hs _
    exact (h s hs p k).trans (E.represents s hs p k).symm
  exact (ae_all_iff.mpr (fun p => ae_all_iff.mpr (comp p))).mono (fun _ a => Law.ext_w a)

end Events
end Graviterra.Primary

#print axioms Graviterra.Primary.Events.good
#print axioms Graviterra.Primary.Events.represents
#print axioms Graviterra.Primary.Events.unique
