import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max

/-!
# Rational nonnegative solutions for integer equations

A rational linear functional taking one to one preserves every equation.
If its image has a negative entry, move toward that image until at least
one coefficient vanishes. Eliminate that variable and repeat.
-/
noncomputable section
namespace Replication.GraphMargin.DelayCover
open Finset

private theorem boundary {K : Type*} (s : Finset K) (a d : K → ℝ)
    (ha : ∀ k ∈ s, 0 ≤ a k) (hd : ∃ k ∈ s, 0 < d k) :
    ∃ (i : K) (t : ℝ), i ∈ s ∧ a i - t * d i = 0 ∧
      ∀ k ∈ s, 0 ≤ a k - t * d k := by
  classical
  have ne : (s.filter fun k => 0 < d k).Nonempty := by
    obtain ⟨k,hk,h⟩ := hd
    exact ⟨k,mem_filter.mpr ⟨hk,h⟩⟩
  obtain ⟨i,hi,least⟩ := exists_min_image _ (fun k => a k / d k) ne
  obtain ⟨si,pi⟩ := mem_filter.mp hi
  refine ⟨i,a i / d i,si,by rw [div_mul_cancel₀ _ pi.ne',sub_self],?_⟩
  intro k hk
  apply sub_nonneg.mpr
  by_cases h : 0 < d k
  · exact (le_div_iff₀ h).mp (least k (mem_filter.mpr ⟨hk,h⟩))
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (ha i si) pi.le)
      (not_lt.mp h)).trans (ha k hk)

/-- Finitely many nonnegative coefficients can be made rational while
preserving an arbitrary family of equations with natural coefficients
and right-hand side one. -/
theorem rational_solution {J K : Type*} (s : Finset K) (g : J → K → ℕ)
    (a : K → ℝ) (ha : ∀ k ∈ s, 0 ≤ a k)
    (eq : ∀ j, ∑ k ∈ s, (g j k : ℝ) * a k = 1) :
    ∃ b : K → ℚ, (∀ k ∈ s, 0 ≤ b k) ∧ ∀ j, ∑ k ∈ s, (g j k : ℚ) * b k = 1 := by
  classical
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ) ≠ 0)
  induction s using Finset.eraseInduction generalizing a with
  | _ s ih =>
    let b := fun k => f (a k)
    have hb (j) : ∑ k ∈ s, (g j k : ℚ) * b k = 1 := by
      have h := congrArg f (eq j)
      rw [map_sum,hf] at h
      simpa only [b,← nsmul_eq_mul,map_nsmul] using h
    by_cases hn : ∀ k ∈ s, 0 ≤ b k
    · exact ⟨b,hn,hb⟩
    push Not at hn
    let d := fun k => a k - (b k : ℝ)
    have pos : ∃ k ∈ s, 0 < d k := by
      obtain ⟨k,hk,h⟩ := hn
      have neg : (b k : ℝ) < 0 := by exact_mod_cast h
      exact ⟨k,hk,sub_pos.mpr (neg.trans_le (ha k hk))⟩
    obtain ⟨i,t,hi,zero,nonneg⟩ := boundary s a d ha pos
    let u := fun k => a k - t * d k
    have eu (j) : ∑ k ∈ s.erase i, (g j k : ℝ) * u k = 1 := by
      have br : ∑ k ∈ s, (g j k : ℝ) * (b k : ℝ) = 1 := by exact_mod_cast hb j
      have ed : ∑ k ∈ s, (g j k : ℝ) * d k = 0 := by
        simp only [d,mul_sub,sum_sub_distrib,eq j,br,sub_self]
      have all : ∑ k ∈ s, (g j k : ℝ) * u k = 1 := by
        simp only [u,mul_sub,mul_left_comm _ t,sum_sub_distrib,← mul_sum,eq j,ed,mul_zero,sub_zero]
      rw [← add_sum_erase s (fun k => (g j k : ℝ) * u k) hi,
        show u i = 0 from zero,mul_zero,zero_add] at all
      exact all
    obtain ⟨v,hv,ev⟩ := ih i hi u (fun k h => nonneg k (mem_erase.mp h).2) eu
    refine ⟨fun k => if k = i then 0 else v k,?_,?_⟩
    · intro k hk
      dsimp only
      split
      · exact le_rfl
      · rename_i e
        exact hv k (mem_erase.mpr ⟨e,hk⟩)
    · intro j
      dsimp only
      rw [← add_sum_erase _ _ hi,if_pos rfl,mul_zero,zero_add,← ev j]
      exact sum_congr rfl fun k hk => by rw [if_neg (mem_erase.mp hk).1]

#print axioms rational_solution
end Replication.GraphMargin.DelayCover
