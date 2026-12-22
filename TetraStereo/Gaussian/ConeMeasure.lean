import TetraStereo.Gaussian.Cone
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Real MeasureTheory Set
noncomputable section
namespace GaussianNoise.Cone
variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- q's are the conditional miss probabilities. S is the cut on which
the sum of the three misses is at most one. R is the joint success rank.
"formal" is inclusion-exclusion with the three pair failure probabilities.
The upper bound for R's complement needs no joint score law. -/
theorem miss_bound {L : Type*} [Lattice L] (d : L → ℝ) (mono : Monotone d)
    (modular : ∀ a b, d (a ⊓ b) + d (a ⊔ b) = d a + d b)
    (s a b c : L) (x y z : E → ℝ)
    (gain : E → ℝ)
    (gains : ∀ t, gain t = max (1 - (x t + y t + z t)) 0)
    (hg : Integrable gain μ)
    (cut : ∫ t, gain t ∂μ = d (s ⊓ a) + d (s ⊓ b) + d (s ⊓ c) - 2*d s)
    (hi : Integrable (fun t => F (x t) (y t) (z t)) μ) :
    (∫ t, 1 - (x t + y t + z t) + max (x t+y t-1) 0 + max (x t+z t-1) 0 +
        max (y t+z t-1) 0 ∂μ) - d (a ⊓ b ⊓ c) ≤ ∫ t, F (x t) (y t) (z t) ∂μ := by
  have h (t : E) : 1 - (x t + y t + z t) + max (x t+y t-1) 0 + max (x t+z t-1) 0 +
      max (y t+z t-1) 0 = F (x t) (y t) (z t) + gain t := by
    rw [gains]
    unfold F
    rw [max_def (1 - _), max_def (x t + y t + z t - 1)]
    split_ifs <;> linarith
  simp_rw [h]
  rw [integral_add hi hg, cut]
  linarith [meet_loss d mono modular s a b c]

/-- A tilted measure need not have finite total mass. Only the masses
of the positive cone and the negative box and integrability are required. -/
theorem diagonal (P : ℝ → ℝ) (prob : ∀ t, P t ∈ Icc (0:ℝ) 1)
    (mono : Monotone P) (symm : ∀ t, P (-t) = 1 - P t)
    (density : P 0 - P (-1/3) ≤ (2/5)*(1/3)) (x y z : E → ℝ)
    {t M : ℝ} (ht : 9 * √2 / 2 ≤ t)
    (hi : Integrable (fun w => F (P (x w)) (P (y w)) (P (z w))) μ)
    (tilt : M ≤ exp (9*t^2/4) * ∫ w, F (P (x w)) (P (y w)) (P (z w)) ∂μ)
    (C B : Set E) (mc : MeasurableSet C) (mb : MeasurableSet B)
    (cc : ∀ w, w ∈ C ↔ inside (x w) (y w) (z w))
    (bb : ∀ w, w ∈ B ↔ box (x w) (y w) (z w))
    (fc : μ C ≠ ⊤) (fb : μ B ≠ ⊤) (hc : μ.real C = 4)
    (hb : μ.real B = (exp (t/(3*√2))-1)^3) : M < 0 := by
  classical
  apply negative ht
  refine tilt.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have ic : Integrable (C.indicator fun _ => (1:ℝ)) μ :=
    (integrable_indicator_iff mc).mpr (integrableOn_const fc)
  have ib : Integrable (B.indicator fun _ => (1/10:ℝ)) μ :=
    (integrable_indicator_iff mb).mpr (integrableOn_const fb)
  have comp := integral_mono hi (ic.sub ib) (fun w => by
    simpa only [Pi.sub_apply, indicator, cc, bb] using
      envelope P prob mono symm density (x w) (y w) (z w))
  simp only [Pi.sub_apply] at comp
  rw [integral_sub ic ib, integral_indicator mc, integral_indicator mb, setIntegral_const,
      setIntegral_const, hc, hb, smul_eq_mul, smul_eq_mul] at comp
  linarith

#print axioms miss_bound
#print axioms diagonal
end GaussianNoise.Cone
