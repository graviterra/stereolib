import TetraStereo.Gaussian.PrimaryDisintegrate

/-!
# Graviterra — realizing any measurable family as event laws

Average the kernel coordinates on each event and use zero coordinates
on null events. These averages satisfy all profile and joint constraints.
The density measures recover the given family almost everywhere. This
is realization as ranked numerical data, independently of operator models.
-/

noncomputable section
namespace Graviterra.Primary.Family
open MeasureTheory Filter
variable {X ι : Type*} [MeasurableSpace X] (F : Family X ι) (μ : Measure X) [IsFiniteMeasure μ]

theorem int_bound {s : Set X} {f : X → ℝ} (hf : Integrable f μ) (hb : ∀ x, f x ≤ 1) :
    (∫ x in s, f x ∂μ) ≤ μ.real s := by
  have h := integral_mono (μ := μ.restrict s) hf.integrableOn (integrable_const (1:ℝ)) hb
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h

omit [IsFiniteMeasure μ] in
theorem average_le_one {s : Set X} {v : ℝ} (h : v ≤ μ.real s) :
    v / μ.real s ≤ 1 := by
  by_cases h0 : μ.real s = 0
  · simp [h0]
  exact (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0))).mpr (by simpa using h)

def average (s : Set X) (i : ι) : Profile where
  w k := (∫ x in s, F.w i k x ∂μ) / μ.real s
  zero := by simp [w,Profile.zero]
  mono := by
    intro j k hj
    exact div_le_div_of_nonneg_right
      (integral_mono (F.int_w i j).integrableOn (F.int_w i k).integrableOn
        (fun x => ((F.atPoint x).primary i).mono hj)) measureReal_nonneg
  concave k := by
    rw [← sub_div,← sub_div,← integral_sub (F.int_w i (k+2)).integrableOn
      (F.int_w i (k+1)).integrableOn,← integral_sub (F.int_w i (k+1)).integrableOn
      (F.int_w i k).integrableOn]
    exact div_le_div_of_nonneg_right
      (integral_mono (F.int_step i (k+1)).integrableOn (F.int_step i k).integrableOn
        (fun x => ((F.atPoint x).primary i).concave k)) measureReal_nonneg
  bound k := average_le_one μ (int_bound μ (F.int_w i k)
      (fun x => ((F.atPoint x).primary i).bound k))

def onEvent (s : Set X) : Law ι where
  primary := F.average μ s
  direct t k := by
    simp only [average,← Finset.sum_div]
    apply average_le_one
    rw [← integral_finset_sum t (fun i _ => (F.int_w i k).integrableOn)]
    exact int_bound μ (integrable_finset_sum t (fun i _ => F.int_w i k))
      (fun x => (F.atPoint x).direct t k)

def measure (i : ι) (k : ℕ) :=
  μ.withDensity (fun x => ENNReal.ofReal (F.w i k x))

theorem measure_real (i : ι) (k : ℕ) {s : Set X} (hs : MeasurableSet s) :
    (F.measure μ i k).real s = ∫ x in s, F.w i k x ∂μ := by
  have h (x : X) : 0 ≤ F.w i k x := ((F.atPoint x).primary i).nonneg k
  rw [measure,measureReal_def,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (F.int_w i k).integrableOn
      (Eventually.of_forall h),ENNReal.toReal_ofReal (integral_nonneg h)]

def events : Events μ ι where
  restricted := F.onEvent μ
  kernel := F.measure μ
  dominated i k := by
    apply le_trans _ (show μ.withDensity 1 ≤ μ from withDensity_one.le)
    exact withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_one.mpr
      (((F.atPoint x).primary i).bound k))
  value s hs i k := by
    rw [F.measure_real μ i k hs]
    change _ = μ.real s * ((∫ x in s, F.w i k x ∂μ) / μ.real s)
    by_cases zero : μ.real s = 0
    · rw [zero,zero_mul]
      exact le_antisymm ((int_bound μ (F.int_w i k)
        (fun x => ((F.atPoint x).primary i).bound k)).trans_eq zero)
        (integral_nonneg (fun x => ((F.atPoint x).primary i).nonneg k))
    rw [mul_div_cancel₀ _ zero]

theorem recover [Countable ι] : F.atPoint =ᵐ[μ] (F.events μ).family.atPoint := by
  apply (F.events μ).unique
  intro s hs i k
  rw [← (F.events μ).value s hs]
  exact (F.measure_real μ i k hs).symm

end Graviterra.Primary.Family

#print axioms Graviterra.Primary.Family.onEvent
#print axioms Graviterra.Primary.Family.events
#print axioms Graviterra.Primary.Family.recover
