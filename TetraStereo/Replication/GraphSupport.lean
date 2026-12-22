import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring

/-!
# Sparsity for graph margins

Choose a smallest set of columns which achieves all row bounds at no
greater cost. A linear relation on it permits a cost-nonincreasing
perturbation up to the first zero coefficient. Thus the columns are
independent. If every column wins on at most one row, each row must
receive exactly one of the remaining columns.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
private theorem direction (g : I → J → ℝ) (s : Finset J)
    (h : ¬LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J)) :
    ∃ d : J → ℝ, (∀ i, ∑ j ∈ s, g i j * d j = 0) ∧
      0 ≤ ∑ j ∈ s, d j ∧ ∃ j ∈ s, 0 < d j := by
  obtain ⟨d, hzero, j, hj, hdj⟩ := not_linearIndepOn_finset_iff.mp h
  have hrow (i : I) : ∑ k ∈ s, g i k * d k = 0 := by
    simpa only [sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_comm]
      using congrFun hzero i
  by_cases hd : 0 ≤ ∑ k ∈ s, d k
  · refine ⟨d, hrow, hd, ?_⟩
    by_contra! hbad
    exact hdj ((sum_eq_zero_iff_of_nonpos hbad).mp ((sum_nonpos hbad).antisymm hd) j hj)
  · refine ⟨fun k => -d k, fun i => ?_, ?_, ?_⟩
    · simp only [mul_neg, sum_neg_distrib, hrow, neg_zero]
    · rw [sum_neg_distrib]
      exact neg_nonneg.mpr (le_of_not_ge hd)
    · by_contra! hbad
      exact hd (sum_nonneg fun k hk => neg_nonpos.mp (hbad k hk))

omit [Fintype I] [Fintype J] in
private theorem eliminate [DecidableEq J] (g : I → J → ℝ) (s : Finset J)
    (h : ¬LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J)) (v : J → ℝ)
    (hv : ∀ j ∈ s, 0 ≤ v j) :
    ∃ j ∈ s, ∃ w : J → ℝ, (∀ k ∈ s.erase j, 0 ≤ w k) ∧
      (∑ k ∈ s.erase j, w k) ≤ ∑ k ∈ s, v k ∧
      ∀ i, ∑ k ∈ s.erase j, g i k * w k = ∑ k ∈ s, g i k * v k := by
  obtain ⟨d, hrow, hcost, k, hk, hdk⟩ := direction g s h
  obtain ⟨j, hj, hm⟩ := exists_min_image (s.filter fun k => 0 < d k)
    (fun k => v k / d k) ⟨k, mem_filter.mpr ⟨hk,hdk⟩⟩
  obtain ⟨hjs, hdj⟩ := mem_filter.mp hj
  let t := v j / d j
  have ht : 0 ≤ t := div_nonneg (hv j hjs) hdj.le
  let w := fun k => v k - t * d k
  have hw : w j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hdj.ne').symm
  refine ⟨j, hjs, w, ?_, ?_, ?_⟩
  · intro a ha
    have has := (mem_erase.mp ha).2
    apply sub_nonneg.mpr
    by_cases hda : 0 < d a
    · exact (le_div_iff₀ hda).mp (hm a (mem_filter.mpr ⟨has,hda⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hda)).trans (hv a has)
  · rw [sum_erase s hw]
    simp only [w, sum_sub_distrib, ← mul_sum]
    exact sub_le_self _ (mul_nonneg ht hcost)
  · intro i
    rw [sum_erase s (a := j) (f := fun k => g i k * w k) (by simp only [hw, mul_zero])]
    calc
      _ = ∑ k ∈ s, (g i k * v k - t * (g i k * d k)) := by
        apply sum_congr rfl
        intro a _
        unfold w
        ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hrow, mul_zero, sub_zero]

/-- All totals can be preserved with at most as many columns as rows,
without increasing the sum of weights. This part allows arbitrary signs. -/
theorem sparse (g : I → J → ℝ) (u : J → ℝ) (hu : 0 ≤ u) :
    ∃ (s : Finset J) (v : J → ℝ), s.card ≤ Fintype.card I ∧
      (∀ j ∈ s, 0 ≤ v j) ∧ (∑ j ∈ s, v j) ≤ ∑ j, u j ∧
      ∀ i, ∑ j ∈ s, g i j * v j = ∑ j, g i j * u j := by
  classical
  let P := fun s : Finset J => ∃ v : J → ℝ, (∀ j ∈ s, 0 ≤ v j) ∧
    (∑ j ∈ s, v j) ≤ ∑ j, u j ∧ ∀ i, ∑ j ∈ s, g i j * v j = ∑ j, g i j * u j
  have all : P univ := ⟨u, fun j _ => hu j, le_rfl, fun _ => rfl⟩
  obtain ⟨s, hs, hm⟩ := exists_min_image (univ.powerset.filter P) Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), all⟩⟩
  obtain ⟨v, hv, hc, hr⟩ := (mem_filter.mp hs).2
  refine ⟨s,v,?_,hv,hc,hr⟩
  have hind : LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J) := by
    by_contra h
    obtain ⟨j, hj, w, hw, hwc, hwr⟩ := eliminate g s h v hv
    have hs' : P (s.erase j) :=
      ⟨w, hw, hwc.trans hc, fun i => (hwr i).trans (hr i)⟩
    exact (card_erase_lt_of_mem hj).not_ge
      (hm _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hs'⟩))
  unfold LinearIndepOn at hind
  rw [← Fintype.card_coe]
  simpa only [Module.finrank_pi] using hind.fintype_card_le_finrank

/-- With one possible winner per column and positive totals, compression
gives exactly one distinct winning column for each row. -/
theorem compress (g : I → J → ℝ) (u : J → ℝ) (hu : 0 ≤ u)
    (hw : ∀ i, 1 ≤ ∑ j, g i j * u j)
    (hs : ∀ i k j, 0 < g i j → 0 < g k j → i = k) :
    ∃ (f : I → J) (x : I → ℝ), Function.Injective f ∧ (∀ i, 0 < g i (f i)) ∧
      0 ≤ x ∧ (∑ i, x i) ≤ ∑ j, u j ∧ ∀ i, 1 ≤ ∑ k, g i (f k) * x k := by
  classical
  obtain ⟨s, v, hcard, hv, hc, hr⟩ := sparse g u hu
  have winner (i : I) : ∃ j ∈ s, 0 < g i j := by
    by_contra! h
    have hn : ∑ j ∈ s, g i j * v j ≤ 0 :=
      sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg (h j hj) (hv j hj)
    rw [hr] at hn
    exact not_lt_of_ge hn (zero_lt_one.trans_le (hw i))
  choose f hf hpos using winner
  have hinj : Function.Injective f := by
    intro i k h
    exact hs i k (f k) (h ▸ hpos i) (hpos k)
  have heq : univ.image f = s := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => hf i
    · rw [card_image_of_injective _ hinj, card_univ]
      exact hcard
  refine ⟨f, fun i => v (f i), hinj, hpos, fun i => hv _ (hf i), ?_, ?_⟩
  · rw [← heq, sum_image hinj.injOn] at hc
    exact hc
  · intro i
    have e := hr i
    rw [← heq, sum_image hinj.injOn] at e
    exact (hw i).trans e.ge

#print axioms sparse
#print axioms compress
end Replication.GraphMargin
