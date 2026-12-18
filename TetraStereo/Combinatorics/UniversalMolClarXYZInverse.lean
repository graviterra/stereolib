import TetraStereo.Combinatorics.UniversalMolClarXYZHamming

/-! # A one-norm inverse estimate independent of the number of fixed bonds -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Product Support Quantum Inertia
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}

theorem reciprocal (c : Chart E) (P Q : Drawing E) :
    Real.sqrt (2 ^ distance c P Q) * affinity c P Q = 1 := by
  have h : 0 ≤ affinity c P Q := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have g := congrArg Real.sqrt (affinity_exact c P Q)
  rwa [Real.sqrt_mul (by positivity),Real.sqrt_sq h,Real.sqrt_one] at g

def strength (c : Chart E) (s : ℕ) : ℝ :=
  Real.sqrt (2 ^ s) * 2 ^ (live c univ).card
def ceiling (c : Chart E) := strength c (live c univ).card

theorem match_bound (c : Chart E) (A : Pair E → ℂ) (d : Pair E) :
    ‖A d‖ ≤ strength c (distance c d.1 d.2) * mass (fun z => Protocol.test (scheme c) z A) := by
  rw [strength,mul_assoc]
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (column c A d) (Real.sqrt_nonneg _))
  rw [mul_left_comm,reciprocal,mul_one]

theorem uniform_bound (c : Chart E) (A : Pair E → ℂ) (d : Pair E) :
    ‖A d‖ ≤ ceiling c * mass (fun z => Protocol.test (scheme c) z A) := by
  apply (match_bound c A d).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (pow_le_pow_right₀ (by norm_num) (distance_bound c _ _))) (by positivity)) (positive _)

variable {r s : ℕ} {V : Ens (Drawing E) r} {W : Ens (Drawing E) s}

def discrepancy (c : Chart E) (B : Ens (Bits I) r) (D : Ens (Bits I) s) :=
  ∑ z, |frequency c B z - frequency c D z|

theorem entry (c : Chart E) (V : Ens (Drawing E) r) (W : Ens (Drawing E) s) (P Q : Drawing E) :
    ‖gram V P Q - gram W P Q‖ ≤ ceiling c * discrepancy c (encode (code E) V) (encode (code E) W) := by
  have t := uniform_bound c (vectorize (gram V) - vectorize (gram W)) (Q,P)
  refine t.trans (le_of_eq (congrArg (ceiling c * ·) ?_))
  unfold mass discrepancy
  apply sum_congr rfl
  intro z _
  change ‖Protocol.test (scheme c) z (vectorize (gram V) - vectorize (gram W))‖ = _
  rw [Protocol.test,map_sub,observation,observation,Protocol.frequency_eq,Protocol.frequency_eq,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

assert_kernel_only reciprocal
assert_kernel_only match_bound
assert_kernel_only uniform_bound
assert_kernel_only entry
end
end TetraStereo.Clar.XYZ
