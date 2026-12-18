import TetraStereo.Combinatorics.UniversalMolClarXYZReference

/-! # An explicit full-table reconstruction estimate -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Product Support Quantum Inertia
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}

theorem rescaled (c : Chart E) (A : Pair E → ℂ) (z : Bits I) :
    total c univ (fun d => A d * (conj (prefactor c) * prefactor c)) z =
      Protocol.test (scheme c) z A := by
  change _ = ∑ d, A d * probe E (projection c z) d
  exact sum_congr rfl (fun d _ => by
    rw [projection,Protocol.coeffs,mul_assoc];rfl)

theorem weighted_entry (h : ∀ z, ‖Protocol.test (scheme c) z A‖ ≤ ε) (d : Pair E) :
    ‖A d‖ * ‖probe E (projection c (anchor I)) d‖ ≤ 2 ^ depth c univ * ε := by
  have r := weighted (c := c) (S := univ)
    (A := fun d => A d * (conj (prefactor c) * prefactor c)) (ε := ε)
    (fun z => by rw [rescaled];exact h z) d (mem_univ _)
  rw [←norm_mul,projection,Protocol.coeffs]
  rw [mul_assoc] at r
  exact r

def amplification (c : Chart E) : ℝ := 4 ^ (Fintype.card I + (live c univ).card)

theorem bound_entry (h : ∀ z, ‖Protocol.test (scheme c) z A‖ ≤ ε) (d : Pair E) :
    ‖A d‖ ≤ amplification c * ε := by
  have p : 0 ≤ ε := (norm_nonneg _).trans (h (anchor I))
  calc
    _ ≤ ‖A d‖ * (4 ^ Fintype.card I * ‖probe E (projection c (anchor I)) d‖) :=
      le_mul_of_one_le_right (norm_nonneg _) (reference c d)
    _ ≤ 4 ^ Fintype.card I * (2 ^ depth c univ * ε) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (weighted_entry h d) (by positivity)
    _ ≤ amplification c * ε := by
      rw [amplification,pow_add,mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ p) (by positivity)
      rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (depth_bound _ _)

variable {r s : ℕ} {V : Ens (Drawing E) r} {W : Ens (Drawing E) s}

theorem coefficients
    (h : ∀ z, |frequency c (encode (code E) V) z - frequency c (encode (code E) W) z| ≤ ε)
    (P Q : Drawing E) : ‖gram V P Q - gram W P Q‖ ≤ amplification c * ε := by
  apply bound_entry (A := vectorize (gram V) - vectorize (gram W)) (c := c) _ (Q,P)
  intro z
  rw [Protocol.test,map_sub,observation,observation,Protocol.frequency_eq,Protocol.frequency_eq,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h z

theorem readout {B : Ens (Bits I) r} {D : Ens (Bits I) s}
    (b : Drawn E B) (e : Drawn E D) (h : ∀ z, |frequency c B z - frequency c D z| ≤ ε)
    {O : Obs (Bits I)} (o : ∀ P Q, ‖pull (code E) O P Q‖ ≤ 1) :
    ‖Quantum.read B O - Quantum.read D O‖ ≤ (Fintype.card (Drawing E) : ℝ)^2 * amplification c * ε := by
  obtain ⟨V,rfl⟩ := encode_iff.mp b
  obtain ⟨W,rfl⟩ := encode_iff.mp e
  rw [compress,compress,Quantum.read,Quantum.read,Quantum.pair,Quantum.pair,←sum_sub_distrib]
  have bound (P : Drawing E) :
      ‖(∑ Q, gram V P Q * pull (code E) O P Q) - ∑ Q, gram W P Q * pull (code E) O P Q‖ ≤
        (Fintype.card (Drawing E) : ℝ) * (amplification c * ε) := by
    rw [←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    rw [←card_univ,←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun Q _ => ?_
    rw [←sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (o P Q)).trans (coefficients h P Q)
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul,sq,mul_assoc] using
    sum_le_sum (s := univ) (fun P _ => bound P)

assert_kernel_only weighted_entry
assert_kernel_only coefficients
assert_kernel_only readout
end
end TetraStereo.Clar.XYZ
