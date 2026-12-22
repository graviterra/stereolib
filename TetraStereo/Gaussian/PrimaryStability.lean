import TetraStereo.Gaussian.PrimaryCountable
import TetraStereo.Gaussian.PrimaryDisintegrate

/-!
# Graviterra — quantitative recovery of individual primary weights

An error bound k times ε on degree-k kernel measures on the countable
panel gives an 8 k² ε bound in integrated absolute error for the
length-k weight. There is no assumption of a pointwise bound on the
observations, nor of a positive lower bound on nonzero weights.
-/

noncomputable section
namespace Graviterra.Primary.Events
open MeasureTheory Set Filter
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

theorem integral_bound {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (fi : Integrable f μ) (gi : Integrable g μ) {δ : ℝ}
    (test : ∀ s : Set X, MeasurableSet s →
      |(∫ x in s, f x ∂μ) - ∫ x in s, g x ∂μ| ≤ δ) :
    (∫ x, |f x - g x| ∂μ) ≤ 2*δ := by
  let s := {x | g x ≤ f x}
  have hs : MeasurableSet s := measurableSet_le hg hf
  have pos : (∫ x in s, |f x - g x| ∂μ) = ∫ x in s, f x - g x ∂μ :=
    setIntegral_congr_fun hs (fun _ hx => abs_of_nonneg (sub_nonneg.mpr hx))
  have neg : (∫ x in sᶜ, |f x - g x| ∂μ) = ∫ x in sᶜ, g x - f x ∂μ := by
    apply setIntegral_congr_fun hs.compl
    intro x hx
    change |f x - g x| = g x - f x
    change ¬ g x ≤ f x at hx
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]
  rw [← integral_add_compl (f := fun x => |f x - g x|) hs (fi.sub gi).abs]
  rw [pos,neg,integral_sub fi.integrableOn gi.integrableOn,
    integral_sub gi.integrableOn fi.integrableOn]
  linarith only [(abs_sub_le_iff.mp (test s hs)).1,(abs_sub_le_iff.mp (test sᶜ hs.compl)).2]

namespace Panel
variable [Countable ι] [IsFiniteMeasure μ] (P : Panel μ) (E F : Events μ ι)
  (i : ι) {ε : ℝ}

theorem stable (k : ℕ)
    (h : ∀ j n, |(E.kernel i j).real (P.cell n) -
      (F.kernel i j).real (P.cell n)| ≤ (j:ℝ)*ε) :
    (∫ x, |E.family.atom (i,k) x - F.family.atom (i,k) x| ∂μ) ≤
      8*((k:ℝ)+1)^2 * ε := by
  rw [show 8*((k:ℝ)+1)^2 * ε = 2*(4*((k:ℝ)+1)^2 * ε) by ring]
  apply integral_bound (E.family.measurable_atom _) (F.family.measurable_atom _)
    (E.family.finiteDensity μ _).int (F.family.finiteDensity μ _).int
  intro s hs
  have u (j : ℕ) := P.bound E F i j (h j) s hs
  have step (j : ℕ) : ((k:ℝ)+1) * (μ.real s * ((E.restricted s).primary i).w j -
      μ.real s * ((F.restricted s).primary i).w j) ≤ ((k:ℝ)+1) * (j*ε) ∧
      ((k:ℝ)+1) * (μ.real s * ((F.restricted s).primary i).w j -
      μ.real s * ((E.restricted s).primary i).w j) ≤ ((k:ℝ)+1) * (j*ε) := by
    have q := abs_sub_le_iff.mp (u j)
    rw [E.value s hs,F.value s hs] at q
    exact ⟨mul_le_mul_of_nonneg_left q.1 (by positivity),
      mul_le_mul_of_nonneg_left q.2 (by positivity)⟩
  have z := step k
  have y := step (k+1)
  have x := step (k+1+1)
  simp only [Nat.cast_add,Nat.cast_one] at y x
  rw [E.finite_event hs,F.finite_event hs]
  change |μ.real s * ((E.restricted s).primary i).weight k -
    μ.real s * ((F.restricted s).primary i).weight k| ≤ _
  rw [abs_sub_le_iff]
  unfold Profile.weight Profile.step
  exact ⟨by linarith only [z.2,y.1,x.2],by linarith only [z.1,y.2,x.1]⟩

end Panel
end Graviterra.Primary.Events

#print axioms Graviterra.Primary.Events.integral_bound
#print axioms Graviterra.Primary.Events.Panel.stable
