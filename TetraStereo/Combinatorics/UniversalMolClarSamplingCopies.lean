import TetraStereo.Combinatorics.UniversalMolClarSamplingExperiment

/-! # A finite uniform copy bound depending only on the varying north edges -/
namespace TetraStereo.Clar.Sampling
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Quantum Product Support
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {n r : ℕ}
  {A : Ens (Bits I) r} {W : Pair E → Bits I → ℂ} {O : Obs (Bits I)} {ε : ℝ}

def chance (p : Bits I → ℝ) (n : ℕ) (event : (Fin n → Bits I) → Prop) :=
  ∑ y, if event y then iid p n y else 0

def budget (c : Chart E) : ℝ := (Fintype.card (Drawing E) : ℝ)^4 * 8 ^ (XYZ.live c univ).card

theorem risk_budget (c : Chart E) :
    (Fintype.card (Pair E) : ℝ)^2 * (XYZ.ceiling c)^2 = budget c := by
  rw [budget,XYZ.ceiling,XYZ.strength,mul_pow,Real.sq_sqrt (by positivity),
    ←pow_mul,mul_comm (XYZ.live c univ).card,pow_mul,←mul_pow]
  simp only [Pair,Fintype.card_prod,Nat.cast_mul]
  ring

theorem budget_bound (c : Chart E) : budget c ≤ 128 ^ (XYZ.live c univ).card := by
  have t : (Fintype.card (Drawing E) : ℝ) ≤ 2 ^ (XYZ.live c univ).card := by
    exact_mod_cast XYZ.count c
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) t 4)
    (show 0 ≤ (8:ℝ) ^ (XYZ.live c univ).card by positivity)).trans
  rw [←pow_mul,mul_comm (XYZ.live c univ).card,pow_mul,←mul_pow]
  norm_num

theorem Unbiased.copies (u : Unbiased c W) (a : Drawn E A) (t : Quantum.read A eye = 1)
    (s : 0 < ε) (k : 0 < n) :
    chance (XYZ.frequency c A) n (fails A W ε) ≤ budget c / (n * ε^2) := by
  obtain ⟨V,rfl⟩ := encode_iff.mp a
  let p := XYZ.frequency c (encode (code E) V)
  have h : Law p := physical c t
  have m := risk h (u.correct V) u.limit k
  rw [risk_budget] at m
  rw [←div_div,le_div_iff₀ (by positivity),chance,sum_mul]
  refine le_trans (sum_le_sum fun y _ => ?_) m
  split
  next f =>
    obtain ⟨O,b,r⟩ := f
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ s.le (r.trans (predict_error V b W y)) 2) ((h.product n).nonneg _)
  rw [zero_mul]
  exact mul_nonneg ((h.product n).nonneg _) (sq_nonneg _)

theorem finite_samples (c : Chart E) :
    ∃ W : Pair E → Bits I → ℂ, Unbiased c W ∧
    ∀ {r n : ℕ} (A : Ens (Bits I) r), Drawn E A → Quantum.read A eye = 1 →
    ∀ ε : ℝ, 0 < ε → 0 < n →
      chance (XYZ.frequency c A) n (fails A W ε) ≤ 128 ^ (XYZ.live c univ).card / (n * ε^2) := by
  obtain ⟨W,u⟩ := exists_weights c
  exact ⟨W,u,fun A a t _ s k => (u.copies a t s k).trans
    (div_le_div_of_nonneg_right (budget_bound c) (by positivity))⟩

assert_kernel_only budget_bound
assert_kernel_only Unbiased.copies
assert_kernel_only finite_samples
end
end TetraStereo.Clar.Sampling
