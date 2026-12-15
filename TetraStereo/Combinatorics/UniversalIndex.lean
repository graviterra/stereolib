import TetraStereo.Combinatorics.UniversalIndexLocal
import TetraStereo.Combinatorics.UniversalIndexSum
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Doubled Cauchy index and the Sturm–Tarski formula over the real numbers

Reciprocity reduces the global index to sign variation at infinity and
the index with numerator and denominator reversed. For a derivative
query each distinct real root contributes twice its query sign. The
calculation retains arbitrary multiplicities and common factors.
-/

namespace TetraStereo.Combinatorics.UniversalIndex

open Polynomial Universal
open scoped Classical

noncomputable section

private theorem index_on (n d : ℝ[X]) (hd : d ≠ 0) (s : Finset ℝ)
    (hs : d.roots.toFinset ⊆ s) : index n d = ∑ x ∈ s, contribution n d x := by
  unfold index
  refine Finset.sum_subset hs ?_
  intro x _ hx
  exact contribution_regular n d x (fun h => hx (Multiset.mem_toFinset.mpr ((mem_roots hd).mpr h)))

theorem reciprocity (n d : ℝ[X]) :
    index n d + index d n = infinitySign (n*d) true - infinitySign (n*d) false := by
  by_cases hn : n = 0
  · simp [hn,infinitySign]
  by_cases hd : d = 0
  · simp [hd,infinitySign]
  let s := n.roots.toFinset ∪ d.roots.toFinset
  have hs : ∀ x, (n*d).eval x = 0 → x ∈ s := by
    intro x hx
    rw [eval_mul,mul_eq_zero] at hx
    exact Finset.mem_union.mpr (hx.imp
      (fun h => Multiset.mem_toFinset.mpr ((mem_roots hn).mpr h))
      (fun h => Multiset.mem_toFinset.mpr ((mem_roots hd).mpr h)))
  rw [index_on n d hd s Finset.subset_union_right,
    index_on d n hn s Finset.subset_union_left,← Finset.sum_add_distrib,← jump_sum _ s hs]
  exact Finset.sum_congr rfl (fun x _ => local_reciprocity n d x hn hd)

/-- At a root of order k+1, differentiating leaves k copies of the linear
factor. Multiplication by the denominator contributes k+1 more copies,
so precisely one sign change survives when the query is nonzero. -/
theorem root_contribution (f g : ℝ[X]) (hf : f ≠ 0) (x : ℝ) (hx : f.IsRoot x) :
    contribution (derivative f * g) f x = 2 * sign (g.eval x) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hf).mpr hx).ne'
  obtain ⟨q,hq,hqx⟩ := factor f hf x
  rw [hk] at hq
  let a := (C (k+1:ℝ) * q + (X-C x) * derivative q) * g
  have ha : a.eval x = (k+1:ℝ) * q.eval x * g.eval x := by simp [a]
  have hnum : derivative f * g = (X-C x)^k * a := by
    rw [hq,derivative_mul,derivative_pow_succ,derivative_X_sub_C,pow_succ]
    unfold a
    ring
  have hkpos : 0 < (k+1:ℝ) := by positivity
  have hd : (X-C x)^f.rootMultiplicity x ∣ derivative f * g ↔ g.eval x = 0 := by
    rw [hk,pow_succ,hnum,mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero _)),
      dvd_iff_isRoot,IsRoot.def,ha]
    simp [mul_eq_zero,hqx,hkpos.ne']
  unfold contribution
  rw [hd]
  by_cases hg : g.eval x = 0
  · simp [hg]
  rw [if_neg hg]
  have hp : derivative f * g * f = (X-C x)^(2*k+1) * (a*q) := by
    calc
      _ = ((X-C x)^k * a) * ((X-C x)^(k+1) * q) := congrArg₂ (· * ·) hnum hq
      _ = _ := by rw [show 2*k+1 = k+(k+1) by omega, pow_add]; ring
  have he : (a*q).eval x = ((k+1:ℝ) * q.eval x ^ 2) * g.eval x := by
    rw [eval_mul,ha]
    ring
  have hpos := mul_pos hkpos (sq_pos_of_ne_zero hqx)
  have hne : (a*q).eval x ≠ 0 := by rw [he]; exact mul_ne_zero hpos.ne' hg
  rw [hp,jump_mul_regular _ _ _ hne,jump_pow,he,sign_mul,Universal.sign_pos hpos,one_mul,
    pow_succ,pow_mul]
  norm_num

theorem sturm_tarski (f g : ℝ[X]) (hf : f ≠ 0) :
    index (derivative f * g) f = 2 * ∑ x ∈ f.roots.toFinset, sign (g.eval x) := by
  rw [index,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x hx
  exact root_contribution f g hf x ((mem_roots hf).mp (Multiset.mem_toFinset.mp hx))

assert_kernel_only reciprocity
assert_kernel_only root_contribution
assert_kernel_only sturm_tarski

end

end TetraStereo.Combinatorics.UniversalIndex
