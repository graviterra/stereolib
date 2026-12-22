import TetraStereo.Gaussian.HatArithmeticCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Graviterra — the arithmetic mean bound for commutator lengths

The collision count gives the full expected log-image inequality with
additive error log (N+1). We sum log t ≤ t - 1 after normalizing by the
upper bound for the mean kernel size.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Real

lemma log_step {μ r k u t : ℝ} (hm : 0 < μ) (hr : 0 < r) (hk : 0 < k)
    (hu : 0 < u) (ht : 0 < t) (he : u = r*k) :
    t*u * (log μ - log r - log t + 1) ≤ μ*k := by
  have hd := mul_pos ht hu
  have hp := mul_pos hm hk
  have h := Real.log_le_sub_one_of_pos (div_pos hp hd)
  rw [Real.log_div hp.ne' hd.ne',Real.log_mul hm.ne' hk.ne',
    Real.log_mul ht.ne' hu.ne',he,Real.log_mul hr.ne' hk.ne'] at h
  rw [he,mul_comm (t*(r*k)),← le_div_iff₀ (by positivity)]
  linarith only [h]

variable {A : Type} [AddCommGroup A] {N : ℕ}

theorem expected_log [Fintype A] [Fintype (AddMonoid.End A)] (f : Free N A)
    (B : AddMonoid.End A) {a : ℤ} (ha : Best B a) :
    log (discrepancy B a) ≤
      (∑ C, log (Nat.card (comm B C).range)) / (Nat.card (AddMonoid.End A) : ℝ) +
        log ((N : ℝ)+1) := by
  let m : ℝ := discrepancy B a
  let r : AddMonoid.End A → ℝ := fun C => Nat.card (comm B C).range
  let k : AddMonoid.End A → ℝ := fun C => Nat.card (comm B C).ker
  let u : ℝ := Nat.card A
  let t : ℝ := (N : ℝ)+1
  let s : ℝ := Nat.card (AddMonoid.End A)
  have pos (X : Type) [Finite X] [Nonempty X] : (0 : ℝ) < Nat.card X := by
    exact_mod_cast (Nat.card_pos (α := X))
  have ht : 0 < t := by unfold t; positivity
  have hu : 0 < u := pos A
  have hs : 0 < s := pos _
  have hb (C : AddMonoid.End A) :
      t*u * (log m - log (r C) - log t + 1) ≤ m*k C := by
    refine log_step (pos _) (pos _) (pos _) hu ht ?_
    unfold u r k
    exact_mod_cast cardinal (comm B C)
  have hc : m * (∑ C, k C) ≤ t*u*s := by
    unfold m k t u s
    exact_mod_cast collision f B ha
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun C _ => hb C)
  rw [← Finset.mul_sum,← Finset.mul_sum] at hm
  have hl := le_of_mul_le_mul_left (hm.trans hc) (mul_pos ht hu)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at hl
  change s * log m - (∑ C, log (r C)) - s * log t + s * 1 ≤ s at hl
  change log m ≤ (∑ C, log (r C)) / s + log t
  rw [← sub_le_iff_le_add,le_div_iff₀ hs]
  linarith only [hl]

#print axioms log_step
#print axioms expected_log

end Graviterra.Hat.Arithmetic
