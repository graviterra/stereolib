import TetraStereo.Combinatorics.UniversalMolClarSamplingLaw

/-! # Squared error of a sum of independent complex scores -/
namespace TetraStereo.Clar.Sampling
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {Y : Type*} [Fintype Y] {p : Y → ℝ} {j n : ℕ} {w : Y → ℂ} {μ : ℂ} {K : ℝ}

def mean (p : Y → ℝ) (w : Y → ℂ) := ∑ z, (p z : ℂ) * w z

theorem mean_shift (h : Law p) (r : mean p w = μ) (u : ℂ) :
    (∑ z, p z * ‖w z - u‖ ^ 2) =
      (∑ z, p z * ‖w z‖ ^ 2) + ‖u‖ ^ 2 - 2 * (μ * conj u).re := by
  have t : (∑ z, p z * (w z * conj u).re) = (μ * conj u).re := by
    rw [←r,mean,sum_mul,Complex.re_sum]
    exact sum_congr rfl fun z _ => by rw [mul_assoc];simp [Complex.mul_re]
  simp only [Complex.sq_norm,Complex.normSq_sub,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [←sum_mul,h.total,one_mul,←t,mul_sum]
  simp only [mul_left_comm (2:ℝ)]

theorem increment (h : Law p) (r : mean p w = μ) (b : ∀ z, ‖w z‖ ≤ K) (a : ℂ) :
    (∑ z, p z * ‖w z - μ + a‖ ^ 2) ≤ K ^ 2 + ‖a‖ ^ 2 := by
  have m : (∑ z, p z * ‖w z‖ ^ 2) ≤ K ^ 2 := by
    have t := sum_le_sum (s := univ) (fun z _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg (w z)) (b z) 2) (h.nonneg z))
    rwa [←sum_mul,h.total,one_mul] at t
  simp_rw [show ∀ z, w z - μ + a = w z - (μ-a) by intro z;ring]
  rw [mean_shift h r,Complex.sq_norm (μ-a),Complex.normSq_sub,map_sub,mul_sub,
    Complex.mul_conj,Complex.sub_re,Complex.ofReal_re,Complex.sq_norm]
  linarith [Complex.normSq_nonneg μ]

def offset (w : Y → ℂ) (μ : ℂ) (y : Fin n → Y) := ∑ i, (w (y i) - μ)

theorem variance (h : Law p) (r : mean p w = μ) (b : ∀ z, ‖w z‖ ≤ K) (n : ℕ) :
    (∑ y, iid p n y * ‖offset w μ y‖ ^ 2) ≤ n * K ^ 2 := by
  induction n with
  | zero => simp [offset]
  | succ n ih =>
    rw [decompose]
    have k (y : Fin n → Y) :
        (∑ z, iid p (n+1) (prepend z y) * ‖offset w μ (prepend z y)‖ ^ 2) ≤
        iid p n y * (K ^ 2 + ‖offset w μ y‖ ^ 2) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (increment h r b (offset w μ y)) ((h.product n).nonneg y))
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [first,mul_assoc]
      rw [offset,Fin.sum_univ_succ];simp [prepend,offset]
    refine (sum_le_sum fun y _ => k y).trans ?_
    simp only [mul_add,sum_add_distrib,←sum_mul,(h.product n).total,Nat.cast_add,Nat.cast_one]
    linarith

assert_kernel_only variance
end
end TetraStereo.Clar.Sampling
