import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Replication defect for the two-line coordinate model, with the
probabilistic symmetry and local rank data displayed as inputs. -/
noncomputable section
open MeasureTheory
namespace GaussianNoise.Strata

theorem extreme (a b : ℝ) :
    max |a+b| |a-b| = |a|+|b| ∧ min |a+b| |a-b| = abs (|a| - |b|) := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith : 0 ≤ a+b)]
    have h : |a-b| ≤ a+b := abs_le.mpr ⟨by linarith,by linarith⟩
    exact ⟨max_eq_left h,min_eq_right h⟩
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (by linarith : 0 ≤ a-b), sub_neg_eq_add]
    have h : |a+b| ≤ a-b := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [max_eq_right h, min_eq_left h, sub_eq_add_neg]; exact ⟨rfl,rfl⟩
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (by linarith : a-b ≤ 0),
      show -a-b = -(a+b) by ring, abs_neg]
    have h : |a+b| ≤ -(a-b) := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [max_eq_right h, min_eq_left h]; exact ⟨by ring,rfl⟩
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by linarith : a+b ≤ 0),
      show -a- -b = -(a-b) by ring, abs_neg]
    have h : |a-b| ≤ -(a+b) := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [max_eq_left h, min_eq_right h]; exact ⟨by ring,rfl⟩

/-- With a negative total offset D, the top tensor alone survives iff
|D| is strictly above the lower order statistic and no larger than the upper. -/
theorem median (a b D : ℝ) (h : D < 0) :
    (0 ≤ D+|a|+|b| ∧ D+|a|-|b| < 0 ∧ D-|a|+|b| < 0 ∧ D-|a|-|b| < 0) ↔
    (min |a+b| |a-b| < |D| ∧ |D| ≤ max |a+b| |a-b|) := by
  rw [(extreme a b).1, (extreme a b).2, abs_of_neg h, abs_lt]
  constructor
  · rintro ⟨u,v,w,_⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨u,v⟩,w⟩
    exact ⟨by linarith, by linarith, by linarith,
      by linarith [abs_nonneg a,abs_nonneg b]⟩

theorem window {b c r s : ℝ} (hb : b ∈ Set.Ioo (-3/4:ℝ) (-1/2))
    (hc : c ∈ Set.Ioo (-3/4:ℝ) (-1/2)) (hr : r ∈ Set.Ioo (1:ℝ) (5/4))
    (hs : s ∈ Set.Ioo (1:ℝ) (5/4)) :
    0 < b+c+r+s ∧ b+c+r-s < 0 ∧ b+c-r+s < 0 ∧ b+c-r-s < 0 := by
  have ⟨h1,h2⟩ := hb
  have ⟨h3,h4⟩ := hc
  have ⟨h5,h6⟩ := hr
  have ⟨h7,h8⟩ := hs
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sixth (a b c neg pos : ℝ) (total : a + b + c = 1)
    (exchange : a = b ∧ b = c) (sign : neg = pos) (part : neg + pos = a) :
    neg = 1/6 := by
  linarith [exchange.1,exchange.2]

theorem defect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Set Ω) (meas : MeasurableSet A) (mass : μ.real A = 1/6)
    (pair triple : Ω → ℝ) (hp : Integrable pair μ) (base : ∫ w, pair w ∂μ = 3/4)
    (ranks : ∀ᵐ w ∂μ, triple w = pair w + A.indicator (fun _ => (1/4:ℝ)) w) :
    (∫ w, triple w ∂μ) = 19/24 ∧ (∫ w, triple w - pair w ∂μ) = 1/24 := by
  have hi : Integrable (A.indicator (fun _ => (1/4:ℝ))) μ :=
    (integrable_const _).indicator meas
  have h := integral_congr_ae (show triple =ᵐ[μ] fun w =>
    pair w + A.indicator (fun _ => (1/4:ℝ)) w from ranks)
  rw [integral_add hp hi, integral_indicator meas, setIntegral_const, mass, base, smul_eq_mul] at h
  have ht : Integrable triple μ := (hp.add hi).congr (Filter.EventuallyEq.symm ranks)
  rw [integral_sub ht hp, base]
  constructor <;> linarith

#print axioms extreme
#print axioms median
#print axioms window
#print axioms sixth
#print axioms defect
end GaussianNoise.Strata
