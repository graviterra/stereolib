import TetraStereo.Combinatorics.UniversalSign
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# One-sided signs of real polynomials

At every finite point, both one-sided signs are eventually constant.
Even powers contribute no sign change and an odd power has jump two.
No squarefreeness or separation parameter is required.
-/

namespace TetraStereo.Combinatorics.UniversalIndex

open Polynomial Filter Universal
open scoped Topology

noncomputable section

theorem factor (p : ℝ[X]) (hp : p ≠ 0) (x : ℝ) :
    ∃ q : ℝ[X], p = (X - C x)^p.rootMultiplicity x * q ∧ q.eval x ≠ 0 := by
  obtain ⟨q,h,e⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  exact ⟨q,h,fun hx => e (dvd_iff_isRoot.mpr hx)⟩

theorem sign_near (p : ℝ[X]) (x : ℝ) (h : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, sign (p.eval y) = sign (p.eval x) := by
  rcases h.lt_or_gt with hn|hp
  · filter_upwards [p.continuousAt.eventually (gt_mem_nhds hn)] with y hy
    rw [Universal.sign_neg hn,Universal.sign_neg hy]
  filter_upwards [p.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  rw [Universal.sign_pos hp,Universal.sign_pos hy]

private theorem sides (p : ℝ[X]) (x : ℝ) :
    ∃ s : ℤ × ℤ, (∀ᶠ y in 𝓝[>] x, sign (p.eval y) = s.1) ∧
      (∀ᶠ y in 𝓝[<] x, sign (p.eval y) = s.2) := by
  by_cases hp : p = 0
  · exact ⟨(0,0),by simp [hp]⟩
  obtain ⟨q,h,hq⟩ := factor p hp x
  refine ⟨(sign (q.eval x),(-1:ℤ)^p.rootMultiplicity x * sign (q.eval x)),?_,?_⟩
  · filter_upwards [(sign_near q x hq).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y he hy
    rw [congrArg (Polynomial.eval y) h,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sign_mul,sign_pow,
      Universal.sign_pos (sub_pos.mpr hy),one_pow,one_mul,he]
  filter_upwards [(sign_near q x hq).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y he hy
  rw [congrArg (Polynomial.eval y) h,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sign_mul,sign_pow,
    Universal.sign_neg (sub_neg.mpr hy),he]

def plus (p : ℝ[X]) (x : ℝ) : ℤ := (sides p x).choose.1
def minus (p : ℝ[X]) (x : ℝ) : ℤ := (sides p x).choose.2
def jump (p : ℝ[X]) (x : ℝ) : ℤ := plus p x - minus p x

theorem near_plus (p : ℝ[X]) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, sign (p.eval y) = plus p x := (sides p x).choose_spec.1

theorem near_minus (p : ℝ[X]) (x : ℝ) :
    ∀ᶠ y in 𝓝[<] x, sign (p.eval y) = minus p x := (sides p x).choose_spec.2

theorem signs_regular (p : ℝ[X]) (x : ℝ) (h : p.eval x ≠ 0) :
    plus p x = sign (p.eval x) ∧ minus p x = sign (p.eval x) := by
  have e := sign_near p x h
  obtain ⟨_,a,b⟩ := ((near_plus p x).and (e.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨_,c,d⟩ := ((near_minus p x).and (e.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a.symm.trans b,c.symm.trans d⟩

theorem jump_regular (p : ℝ[X]) (x : ℝ) (h : p.eval x ≠ 0) : jump p x = 0 := by
  obtain ⟨a,b⟩ := signs_regular p x h
  rw [jump,a,b,sub_self]

@[simp] theorem jump_zero (x : ℝ) : jump 0 x = 0 := by
  obtain ⟨_,a⟩ := (near_plus 0 x).exists
  obtain ⟨_,b⟩ := (near_minus 0 x).exists
  simp [jump,← a,← b]

theorem jump_mul_regular (p q : ℝ[X]) (x : ℝ) (h : q.eval x ≠ 0) :
    jump (p*q) x = jump p x * sign (q.eval x) := by
  have e := sign_near q x h
  obtain ⟨_,a,b,c⟩ := ((near_plus (p*q) x).and ((near_plus p x).and
    (e.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨_,d,f,g⟩ := ((near_minus (p*q) x).and ((near_minus p x).and
    (e.filter_mono nhdsWithin_le_nhds))).exists
  rw [jump,← a,← d,eval_mul,eval_mul,sign_mul,sign_mul,b,c,f,g,jump,sub_mul]

theorem jump_pow (x : ℝ) (k : ℕ) : jump ((X-C x)^k) x = 1 - (-1:ℤ)^k := by
  obtain ⟨y,a,b⟩ := ((near_plus ((X-C x)^k) x).and self_mem_nhdsWithin).exists
  obtain ⟨z,d,f⟩ := ((near_minus ((X-C x)^k) x).and self_mem_nhdsWithin).exists
  rw [jump,← a,← d,eval_pow,eval_pow,eval_sub,eval_sub,eval_X,eval_X,eval_C,eval_C,
    sign_pow,sign_pow,Universal.sign_pos (sub_pos.mpr b),Universal.sign_neg (sub_neg.mpr f),one_pow]

assert_kernel_only jump_regular
assert_kernel_only jump_mul_regular
assert_kernel_only jump_pow

end

end TetraStereo.Combinatorics.UniversalIndex
