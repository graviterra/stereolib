import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Lower cost for arbitrary gains by assigning positions to rivals

Each ordered pair receives a budget of positions. A bin contains
too few positions of its owner to exceed the losses from the rival.
All bins for a fixed owner cannot cover its entire positive set.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

private theorem fill_bins {I W : Type*} (s : Finset I) (t : Finset W)
    (a : W → ℝ) (c : I → ℕ) (b : I → ℝ)
    (room : t.card ≤ ∑ i ∈ s, c i)
    (fits : ∀ i ∈ s, ∀ u ⊆ t, u.card ≤ c i → (∑ w ∈ u, a w) ≤ b i) :
    (∑ w ∈ t, a w) ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have et : t = ∅ := card_eq_zero.mp (by simpa using room)
    simp [et]
  | @insert i s hi ih =>
    rw [sum_insert hi] at room ⊢
    obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (min_le_left t.card (c i))
    have h1 := fits i (mem_insert_self i s) u hu (hc.trans_le (min_le_right _ _))
    have h2 : (t \ u).card ≤ ∑ j ∈ s, c j := by
      rw [card_sdiff_of_subset hu,hc]
      omega
    have h3 := ih (t \ u) h2 (fun j hj r hr =>
      fits j (mem_insert_of_mem hj) r (hr.trans sdiff_subset))
    rw [← sum_sdiff hu]
    linarith

variable {I W : Type*} [Fintype I] [Fintype W]

/-- Each occurrence is a distinct position. Blocking only needs to hold
for subsets of the given word. The ordered-pair sum counts edges twice. -/
theorem slot_cost (q : I → I → ℕ) (diag : ∀ i, q i i = 0) (g : I → W → ℝ)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k)
    (win : ∀ i, 0 < ∑ w, g i w)
    (block : ∀ i k, i ≠ k → ∀ s : Finset W, s.card ≤ q i k + 1 →
      (∑ w ∈ s, g i w) ≤ 0 ∨ (∑ w ∈ s, g k w) ≤ 0) :
    2 * Fintype.card I + ∑ i, ∑ k, q i k ≤ 2 * Fintype.card W := by
  classical
  let P := fun i => univ.filter fun w => 0 < g i w
  have hp {i w} : w ∈ P i ↔ 0 < g i w := by simp [P]
  have partition : ∑ i, (P i).card ≤ Fintype.card W := by
    simp only [card_eq_sum_ones, P, sum_filter]
    rw [sum_comm, ← card_univ, card_eq_sum_ones]
    apply sum_le_sum
    intro w _
    by_cases h : ∃ i, 0 < g i w
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i, if_pos hi]
      · intro k _ hk
        exact if_neg fun h => hk (single _ _ _ h hi)
      · simp
    · push Not at h
      simp [not_lt.mpr (h _)]
  let loss := fun i k => if i = k then 0 else -(∑ w ∈ P k, g i w)
  have neg {i k : I} (e : i ≠ k) {w : W} (h : w ∈ P k) : g i w ≤ 0 :=
    le_of_not_gt fun u => e (single _ _ _ u (hp.mp h))
  have nn (i k) : 0 ≤ loss i k := by
    unfold loss
    split
    · exact le_rfl
    · rename_i e
      exact neg_nonneg.mpr (sum_nonpos fun _ hw => neg e hw)
  have more (i) : (∑ k, loss i k) < ∑ w ∈ P i, g i w := by
    have h : (∑ w, g i w) ≤ ∑ k, ∑ w ∈ P k, g i w := by
      simp only [P,sum_filter]
      rw [sum_comm (s := (univ : Finset I))]
      apply sum_le_sum
      intro w _
      by_cases h : ∃ k, 0 < g k w
      · obtain ⟨k,hk⟩ := h
        rw [sum_eq_single k, if_pos hk]
        · intro j _ hj
          exact if_neg fun t => hj (single _ _ _ t hk)
        · simp
      · push Not at h
        simpa [not_lt.mpr (h _)] using h i
    rw [← add_sum_erase univ (fun k => loss i k) (mem_univ i)]
    rw [← add_sum_erase univ (fun k => ∑ w ∈ P k, g i w) (mem_univ i)] at h
    have z : ∑ k ∈ univ.erase i, loss i k = -(∑ k ∈ univ.erase i, ∑ w ∈ P k, g i w) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun k hk => if_neg (mem_erase.mp hk).1.symm
    rw [z,show loss i i = 0 by simp [loss]]
    linarith [win i]
  have pick (i k : I) : ∃ u : Finset W, u ⊆ P i ∧ loss i k < ∑ w ∈ u, g i w ∧
      ∀ v ⊆ P i, v.card < u.card → ∑ w ∈ v, g i w ≤ loss i k := by
    let s := (P i).powerset.filter fun v => loss i k < ∑ w ∈ v, g i w
    have h : P i ∈ s := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
      (single_le_sum (f := loss i) (fun a _ => nn i a) (mem_univ k)).trans_lt (more i)⟩
    obtain ⟨u,hu,mi⟩ := exists_min_image s Finset.card ⟨_,h⟩
    refine ⟨u,mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
    intro v hv lt
    exact le_of_not_gt fun z => lt.not_ge (mi v (mem_filter.mpr ⟨mem_powerset.mpr hv,z⟩))
  choose U sub large small using pick
  have pos (i k) : 0 < (U i k).card := by
    have z := (nn i k).trans_lt (large i k)
    by_contra! e
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero e),sum_empty] at z
    exact lt_irrefl _ z
  let c := fun i k => (U i k).card - 1
  have bound (i) : 1 + (∑ k, c i k) ≤ (P i).card := by
    by_contra! h
    apply (more i).not_ge
    apply fill_bins univ (P i) (g i) (c i) (loss i) (by omega)
    intro k _ u hu hc
    have p := pos i k
    unfold c at hc
    exact small i k u hu (by omega)
  have wins {i k : I} (e : i ≠ k) : 0 < ∑ w ∈ U i k ∪ U k i, g i w := by
    have d : Disjoint (U i k) (U k i) := disjoint_left.mpr fun w h1 h2 =>
      e (single _ _ w (hp.mp (sub i k h1)) (hp.mp (sub k i h2)))
    rw [sum_union d]
    have n : ∑ w ∈ P k \ U k i, g i w ≤ 0 :=
      sum_nonpos fun _ hw => neg e (mem_sdiff.mp hw).1
    have eq := sum_sdiff (f := g i) (sub k i)
    have a := large i k
    rw [show loss i k = -(∑ w ∈ P k, g i w) from if_neg e] at a
    linarith
  have pair (i k) : q i k ≤ c i k + c k i := by
    by_cases e : i = k
    · subst k
      simp [diag]
    by_contra! h
    have hcard := card_union_le (U i k) (U k i)
    unfold c at h
    rcases block i k e (U i k ∪ U k i) (by omega) with z | z
    · exact (wins e).not_ge z
    · rw [union_comm] at z
      exact (wins (Ne.symm e)).not_ge z
  have rows := (sum_le_sum (s := univ) fun i _ => bound i).trans partition
  rw [sum_add_distrib] at rows
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at rows
  have edges := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun k _ => pair i k
  simp only [sum_add_distrib] at edges
  have flip : (∑ i, ∑ k, c k i) = ∑ i, ∑ k, c i k := sum_comm
  rw [flip] at edges
  omega

#print axioms slot_cost
end Replication.GraphMargin
