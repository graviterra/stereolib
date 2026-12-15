import TetraStereo.KernelOnly
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

/-!
# An exponential algebraic degree from iterated squaring

The specialized Eisenstein argument uses only reduction modulo two and
Gauss's lemma. It applies to every positive exponent, including composites.
-/

namespace TetraStereo.Combinatorics.Universal.Design.Degree

open Polynomial

private theorem even_constant {n : ℕ} {f : ℤ[X]} (hf : f.Monic)
    (hn : f.natDegree ≠ 0) (hd : f.map (Int.castRingHom (ZMod 2)) ∣ X^n) :
    (2 : ℤ) ∣ f.coeff 0 := by
  let φ := Int.castRingHom (ZMod 2)
  obtain ⟨k,_,assoc⟩ := (dvd_prime_pow prime_X n).mp hd
  have eq : f.map φ = X^k := eq_of_monic_of_associated (hf.map φ) (monic_X.pow k) assoc
  have deg := congrArg natDegree eq
  rw [hf.natDegree_map,natDegree_X_pow] at deg
  have pos : 0 ≠ k := deg ▸ hn.symm
  have c := congrArg (fun p => p.coeff 0) eq
  simp only [coeff_map,coeff_X_pow,if_neg pos] at c
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff 0) 2).mp c

theorem irreducible_int {n : ℕ} (hn : 0 < n) :
    Irreducible (X^n - C 2 : ℤ[X]) := by
  apply (monic_X_pow_sub_C (2:ℤ) hn.ne').irreducible_iff_natDegree.mpr
  constructor
  · intro eq
    have d := congrArg natDegree eq
    rw [natDegree_X_pow_sub_C,natDegree_one] at d
    exact hn.ne' d
  intro f g hf hg eq
  by_cases a : f.natDegree = 0
  · exact Or.inl a
  by_cases b : g.natDegree = 0
  · exact Or.inr b
  let φ := Int.castRingHom (ZMod 2)
  have red : f.map φ * g.map φ = X^n := by
    have zero : φ 2 = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).mpr (by norm_num)
    rw [← Polynomial.map_mul,eq,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,zero,map_zero,sub_zero]
  have u := even_constant hf a (show f.map φ ∣ X^n from ⟨_,red.symm⟩)
  have v := even_constant hg b (show g.map φ ∣ X^n from ⟨_,red.symm.trans (mul_comm _ _)⟩)
  have c := mul_dvd_mul u v
  rw [← mul_coeff_zero,eq,coeff_sub,coeff_X_pow,if_neg hn.ne,coeff_C_zero] at c
  norm_num at c

theorem irreducible_rat {n : ℕ} (hn : 0 < n) :
    Irreducible (X^n - C 2 : ℚ[X]) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic_X_pow_sub_C (2:ℤ) hn.ne').isPrimitive).mp (irreducible_int hn)
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_ofNat] at h
  exact h

theorem degree {n : ℕ} (hn : 0 < n) {r : ℝ} (eq : r^n = 2) :
    (minpoly ℚ r).natDegree = n := by
  have val : aeval r (X^n - C 2 : ℚ[X]) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C,eq,map_ofNat,sub_self]
  rw [← minpoly.eq_of_irreducible_of_monic (irreducible_rat hn) val
    (monic_X_pow_sub_C 2 hn.ne'),natDegree_X_pow_sub_C]

theorem root {n : ℕ} (hn : 2 ≤ n) :
    ∃ r : ℝ, 1 < r ∧ r < 2 ∧ r^n = 2 ∧ (minpoly ℚ r).natDegree = n ∧
      ∀ x : ℝ, 0 < x → x^n = 2 → x = r := by
  have upper : (2:ℝ) < 2^n := by
    simpa only [pow_one] using pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
      (show 1 < n from hn)
  have cont : Continuous (fun x : ℝ => x^n) := continuous_id.pow n
  obtain ⟨r,hr,eq⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2)
    cont.continuousOn (show (2:ℝ) ∈ Set.Ioo (1^n) (2^n) from ⟨by norm_num,upper⟩)
  have hp := lt_trans (by decide : 0 < 1) (show 1 < n from hn)
  refine ⟨r,hr.1,hr.2,eq,degree hp eq,?_⟩
  intro x hx h
  exact (pow_left_inj₀ hx.le (zero_le_one.trans hr.1.le) hp.ne').mp (h.trans eq.symm)

theorem double {k : ℕ} (hk : 0 < k) :
    ∃ r : ℝ, 1 < r ∧ r < 2 ∧ r^(2^k) = 2 ∧ (minpoly ℚ r).natDegree = 2^k ∧
      ∀ x : ℝ, 0 < x → x^(2^k) = 2 → x = r :=
  root (one_lt_pow₀ (by decide : (1:ℕ) < 2) hk.ne')

theorem square_step (r : ℝ) (k : ℕ) : r^(2^(k+1)) = (r^(2^k))^2 := by
  rw [pow_succ,pow_mul]

assert_kernel_only irreducible_int
assert_kernel_only irreducible_rat
assert_kernel_only degree
assert_kernel_only root
assert_kernel_only double
assert_kernel_only square_step

end TetraStereo.Combinatorics.Universal.Design.Degree
