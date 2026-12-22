import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An entire directional moment series with negative value at one has a
finite polynomial-square obstruction, with explicit truncation polynomials. -/
noncomputable section
open Polynomial Finset Filter
open scoped Topology
namespace GaussianNoise.Square

def half (n : ℕ) : ℝ := 1 / (2^n * (Nat.factorial n : ℝ))
def trunc (N : ℕ) : ℝ[X] := ∑ i ∈ range N, monomial i (half i)
def moment (m : ℕ → ℝ) (p : ℝ[X]) := ∑' k, p.coeff k * m k

lemma coeff (N k : ℕ) : (trunc N).coeff k = if k < N then half k else 0 := by
  simp [trunc, finset_sum_coeff, coeff_monomial]

lemma full (k : ℕ) :
    (∑ i ∈ range (k+1), half i * half (k-i)) = 1 / (Nat.factorial k : ℝ) := by
  calc
    _ = ∑ i ∈ range (k+1), (k.choose i : ℝ) / (2^k * (Nat.factorial k : ℝ)) := by
      refine sum_congr rfl fun i hi => ?_
      have h : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      have e : (k.choose i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (k-i) : ℝ) =
          Nat.factorial k := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
      have d : (2 : ℝ)^i * 2^(k-i) = 2^k := by rw [← pow_add, Nat.add_sub_of_le h]
      unfold half
      have h1 : (Nat.factorial i : ℝ) ≠ 0 := by positivity
      have h2 : (Nat.factorial (k-i) : ℝ) ≠ 0 := by positivity
      have h3 : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      field_simp
      rw [← d, ← e]
      ring
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      field_simp

lemma partial_coeff (N k : ℕ) :
    (trunc N ^ 2).coeff k ∈ Set.Icc (0:ℝ) (1/(Nat.factorial k : ℝ)) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← full]
  constructor
  · refine sum_nonneg fun i _ => ?_
    simp only [coeff,half]
    split_ifs <;> positivity
  · refine sum_le_sum fun i _ => ?_
    simp only [coeff,half]
    split_ifs <;> simp <;> positivity

lemma stable {N k : ℕ} (h : k < N) : (trunc N ^ 2).coeff k = 1/(Nat.factorial k : ℝ) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← full]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [coeff, if_pos (show i < N by omega), if_pos (show k-i < N by omega)]

theorem negative_square (m : ℕ → ℝ) {M : ℝ}
    (series : HasSum (fun k => 1/(Nat.factorial k : ℝ)*m k) M) (neg : M < 0) :
    ∃ p : ℝ[X], moment m (p^2) < 0 := by
  have lim : Tendsto (fun n => moment m (trunc n ^ 2)) atTop (𝓝 M) := by
    rw [← series.tsum_eq]
    apply tendsto_tsum_of_dominated_convergence
      (f := fun n k => (trunc n ^ 2).coeff k * m k) series.summable.norm
    · intro k
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop k] with n hn
      simp only [stable hn]
    · refine Eventually.of_forall fun n k => ?_
      have h := partial_coeff n k
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]
      exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds neg)).exists
  exact ⟨trunc n,hn⟩

#print axioms partial_coeff
#print axioms stable
#print axioms negative_square
end GaussianNoise.Square
