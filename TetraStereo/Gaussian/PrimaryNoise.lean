import TetraStereo.Gaussian.PrimaryStability
import TetraStereo.Gaussian.PrimaryProbe

/-!
# Graviterra — from one-probe errors to primary weight errors

For each fixed polynomial p and length j, only the observations at the
three neighbouring powers enter. A uniform additive error ε in the
unnormalized event agreement readings gives integrated absolute error at
most 8 j² deg(p) ε in the recovered length-j weight.
-/

noncomputable section
namespace Graviterra.Primary.Reading
open MeasureTheory Chain
variable {K V W P Q X ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] [AddCommGroup W] [Module K W]
  [AddCommGroup Q] [Module K Q] [MeasurableSpace X] {μ : Measure X}
  [Countable ι] [IsFiniteMeasure μ] {E F : Events μ ι} {i : ι}
  {T : Module.End K P} {U : Module.End K Q}

theorem stability (panel : Events.Panel μ) (p : Sample K) (k : ℕ)
    (A : ∀ ℓ, Reading T (powSample p ℓ) E i (ℓ+1) V)
    (B : ∀ ℓ, Reading U (powSample p ℓ) F i (ℓ+1) W) {ε : ℝ}
    (h : ∀ ℓ n, |(A ℓ).report (panel.cell n) - (B ℓ).report (panel.cell n)| ≤ ε) :
    (∫ x, |E.family.atom (i,k) x - F.family.atom (i,k) x| ∂μ) ≤
      8*((k:ℝ)+1)^2 * ((p.n:ℝ)+1) * ε := by
  rw [mul_assoc _ ((p.n:ℝ)+1) ε]
  apply panel.stable
  intro j n
  cases j with
  | zero =>
    rw [E.value _ (panel.meas n), F.value _ (panel.meas n),Profile.zero,Profile.zero]
    simp
  | succ ℓ =>
    rw [(A ℓ).exact _ (panel.meas n),(B ℓ).exact _ (panel.meas n),← mul_sub,abs_mul,
      abs_of_pos (by positivity),size_pow,Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_left (h ℓ n) (by positivity)).trans_eq
    ring

end Graviterra.Primary.Reading

#print axioms Graviterra.Primary.Reading.stability
