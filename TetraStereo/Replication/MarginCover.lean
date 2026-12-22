import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite weighted covering of the sign cube

A sign row is good for a vector if it captures at least a prescribed
fraction of its one-norm. We count good neighbors in a Hamming layer
and use the union bound over finite lists of sign rows.
-/

noncomputable section
namespace Replication.Margin
open Finset
variable {β : Type*} [Fintype β] [DecidableEq β]

private lemma through_point (k : ℕ) (j : β) :
    ((powersetCard (k+1) univ).filter (fun E : Finset β => j ∈ E)).card ≤
      (Fintype.card β - 1).choose k := by
  have he : ((powersetCard (k+1) univ).filter (fun E : Finset β => j ∈ E)) ⊆
      (powersetCard k (univ.erase j)).image (fun E => insert j E) := by
    intro E h
    obtain ⟨hE,hj⟩ := mem_filter.mp h
    refine mem_image.mpr ⟨E.erase j, mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),
      by simp [card_erase_of_mem hj, (mem_powersetCard.mp hE).2]⟩, insert_erase hj⟩
  apply (card_le_card he).trans
  apply card_image_le.trans
  simp [card_powersetCard, card_erase_of_mem]

private lemma mass (k : ℕ) (y : β → ℝ) :
    (∑ E ∈ powersetCard (k+1) (univ : Finset β), ∑ j ∈ E, |y j|) ≤
      ((Fintype.card β - 1).choose k : ℝ) * ∑ j, |y j| := by
  have eq (E : Finset β) : ∑ j ∈ E, |y j| = ∑ j, if j ∈ E then |y j| else 0 := by simp
  simp_rw [eq]
  simp only [mem_univ, if_true]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (through_point k j)) (abs_nonneg _)

def FewErrors (d k h : ℕ) (x : ℝ) : Prop :=
  2 * ((d-1).choose k : ℝ) ≤ (1-x)*((d.choose (k+1) : ℝ) - h)

private lemma good_layer {k h : ℕ} {x : ℝ} (hx : x < 1) (hh : FewErrors (Fintype.card β) k h x)
    (y : β → ℝ) (hy : 0 < ∑ j, |y j|) :
    h ≤ ((powersetCard (k+1) univ).filter
      (fun E : Finset β => 2*(∑ j ∈ E, |y j|) ≤ (1-x)*∑ j, |y j|)).card := by
  let S := powersetCard (k+1) (univ : Finset β)
  let P (E : Finset β) := 2*(∑ j ∈ E, |y j|) ≤ (1-x)*∑ j, |y j|
  let B := S.filter fun E => ¬ P E
  have hsum : ((B.card : ℝ)*(1-x)) * (∑ j, |y j|) ≤
      2*((Fintype.card β - 1).choose k : ℝ) * (∑ j, |y j|) := by
    rw [mul_assoc, mul_assoc, ← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (mul_le_mul_of_nonneg_left (mass k y) (by norm_num : (0 : ℝ) ≤ 2))
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset (fun E => ¬P E) S)
        (f := fun E => ∑ j ∈ E, |y j|) (fun _ _ _ => sum_nonneg (fun _ _ => abs_nonneg _)))
        (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_sum (a := (2 : ℝ))]
    exact sum_le_sum (fun E hE => (lt_of_not_ge (mem_filter.mp hE).2).le)
  have hle : (B.card : ℝ) ≤ ((Fintype.card β).choose (k+1) : ℝ) - h := by
    unfold FewErrors at hh
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
    rw [mul_comm (1-x)] at hh
    exact (le_of_mul_le_mul_right hsum hy).trans hh
  have he : (S.filter P).card + B.card = (Fintype.card β).choose (k+1) := by
    unfold B
    rw [card_filter_add_card_filter_not]
    simp [S, card_powersetCard]
  change h ≤ (S.filter P).card
  apply (Nat.cast_le (α := ℝ)).mp
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_add] at he'
  linarith only [he', hle]

def sign (S : Finset β) (j : β) : ℝ := if j ∈ S then 1 else -1

private def flip (y : β → ℝ) (E : Finset β) : Finset β :=
  univ.filter fun j => (0 ≤ y j) ↔ j ∉ E

private lemma flip_inj (y : β → ℝ) : Function.Injective (flip y) := by
  intro A B h
  ext j
  have he := Finset.ext_iff.mp h j
  by_cases hj : 0 ≤ y j <;> simp [flip, hj] at he <;> tauto

private lemma flip_dot (y : β → ℝ) (E : Finset β) :
    ∑ j, sign (flip y E) j * y j = (∑ j, |y j|) - 2*∑ j ∈ E, |y j| := by
  have eq (j : β) : sign (flip y E) j * y j = |y j| - 2*(if j ∈ E then |y j| else 0) := by
    by_cases hj : 0 ≤ y j
    · by_cases he : j ∈ E <;> simp [sign, flip, he, hj, abs_of_nonneg hj]; ring
    · by_cases he : j ∈ E <;> simp [sign, flip, he, hj, abs_of_neg (lt_of_not_ge hj)]; ring
  simp_rw [eq, sum_sub_distrib, ← mul_sum]
  simp

def hits (x : ℝ) (y : β → ℝ) (S : Finset β) : Prop :=
  x*(∑ j, |y j|) ≤ ∑ j, sign S j * y j

instance (x : ℝ) (y : β → ℝ) : DecidablePred (hits x y) := fun S => by
  unfold hits
  infer_instance

theorem count_hits {k h : ℕ} {x : ℝ} (hx : x < 1) (hh : FewErrors (Fintype.card β) k h x)
    (y : β → ℝ) (hy : 0 < ∑ j, |y j|) :
    h ≤ (univ.filter (hits x y)).card := by
  have hl := good_layer hx hh y hy
  apply hl.trans
  rw [← card_image_of_injective _ (flip_inj y)]
  apply card_le_card
  intro S hS
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hS
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  unfold hits
  rw [flip_dot]
  linarith only [(mem_filter.mp hE).2]

/-- A deterministic existence bound from counting lists avoiding one of
the prescribed vectors. -/
theorem sign_cover {ν : Type*} [Fintype ν] (y : ν → β → ℝ)
    (hy : ∀ t, 0 < ∑ j, |y t j|) {k h m : ℕ} {x : ℝ} (hx : x < 1)
    (hh : FewErrors (Fintype.card β) k h x)
    (hn : Fintype.card ν * (2^Fintype.card β - h)^m < (2^Fintype.card β)^m) :
    ∃ C : Fin m → Finset β, ∀ t, ∃ i, hits x (y t) (C i) := by
  classical
  let bad (t : ν) := univ.filter (fun S => ¬ hits x (y t) S)
  have bad_card (t : ν) : (bad t).card ≤ 2^Fintype.card β - h := by
    have he := card_filter_add_card_filter_not (s := univ) (hits x (y t))
    rw [card_univ, Fintype.card_finset] at he
    have hl := count_hits hx hh (y t) (hy t)
    unfold bad
    omega
  let avoid (t : ν) := Fintype.piFinset (fun _ : Fin m => bad t)
  have havoid : (univ.biUnion avoid).card < (univ : Finset (Fin m → Finset β)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin]
    apply lt_of_le_of_lt _ hn
    apply card_biUnion_le.trans
    have hrow (t : ν) : (avoid t).card ≤ (2^Fintype.card β - h)^m := by
      unfold avoid
      rw [Fintype.card_piFinset_const]
      exact Nat.pow_le_pow_left (bad_card t) _
    simpa using sum_le_sum (s := univ) (fun t _ => hrow t)
  obtain ⟨C,_,hC⟩ := exists_mem_notMem_of_card_lt_card havoid
  refine ⟨C, fun t => ?_⟩
  by_contra! hf
  exact hC (mem_biUnion.mpr ⟨t, mem_univ _, Fintype.mem_piFinset.mpr
    (fun i => mem_filter.mpr ⟨mem_univ _, hf i⟩)⟩)

#print axioms count_hits
#print axioms sign_cover

end Replication.Margin
