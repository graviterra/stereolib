import TetraStereo.KernelOnly
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

/-!
# Restricting a difference basis to an arbitrary subgroup

All pairs with quotient in the subgroup lie in one right coset.
Within each occupied coset translate the sampled addresses on the
right by the inverse of a common representative. This retains their
ordered quotients in a possibly noncommutative group. All representatives
become the identity, saving at least one sample per extra occupied coset.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex
open Finset

variable {M : Type*} [Group M]

section Executable
variable (K : Subgroup M) [DecidablePred (· ∈ K)] (L : List M)

/-- Choose the first address in the same right coset as `a`.
The default is unreachable for members of the input list. -/
def anchor (a : M) : M :=
  (L.find? (fun b => decide (a * b⁻¹ ∈ K))).getD 1

def moveInside (a : M) : M := a * (anchor K L a)⁻¹

theorem anchor_spec {a : M} (ha : a ∈ L) :
    anchor K L a ∈ L ∧ moveInside K L a ∈ K := by
  unfold moveInside anchor
  cases e : L.find? (fun b => decide (a * b⁻¹ ∈ K)) with
  | some x =>
    have hit := List.find?_some e
    exact ⟨List.mem_of_find?_eq_some e,of_decide_eq_true hit⟩
  | none =>
    exact False.elim (List.find?_eq_none.mp e a ha
      (decide_eq_true (by rw [mul_inv_cancel]; exact K.one_mem)))

private theorem same_anchor {a b : M} (h : a * b⁻¹ ∈ K) :
    anchor K L a = anchor K L b := by
  have test : (fun c => decide (a * c⁻¹ ∈ K)) = (fun c => decide (b * c⁻¹ ∈ K)) := by
    funext c
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro e
      simpa [mul_assoc] using K.mul_mem (K.inv_mem h) e
    · intro e
      simpa [mul_assoc] using K.mul_mem h e
  unfold anchor
  rw [test]

theorem quotient_kept {a b : M} (h : a * b⁻¹ ∈ K) :
    moveInside K L a * (moveInside K L b)⁻¹ = a * b⁻¹ := by
  simp [moveInside,same_anchor K L h,mul_assoc]

theorem anchor_iff {a b : M} (ha : a ∈ L) (hb : b ∈ L) :
    anchor K L a = anchor K L b ↔ a * b⁻¹ ∈ K := by
  refine ⟨fun e => ?_,same_anchor K L⟩
  simpa [moveInside,e,mul_assoc] using
    K.mul_mem (anchor_spec K L ha).2 (K.inv_mem (anchor_spec K L hb).2)

variable [DecidableEq M]

def compressList : Finset M := L.toFinset.image (moveInside K L)

/-- The occupied cosets are represented by the distinct anchors. -/
theorem compress_saving :
    (compressList K L).card + (L.toFinset.image (anchor K L)).card ≤ L.toFinset.card + 1 := by
  let B := L.toFinset
  let A := B.image (anchor K L)
  have sub : A ⊆ B := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact List.mem_toFinset.mpr (anchor_spec K L (List.mem_toFinset.mp hb)).1
  have bound : compressList K L ⊆ insert 1 ((B \ A).image (moveInside K L)) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    by_cases e : a ∈ A
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp e
      have hit : b * (anchor K L b)⁻¹ ∈ K := (anchor_spec K L (List.mem_toFinset.mp hb)).2
      exact mem_insert.mpr (.inl (by rw [moveInside,← same_anchor K L hit,mul_inv_cancel]))
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨a,mem_sdiff.mpr ⟨ha,e⟩,rfl⟩))
  have s : (compressList K L).card ≤ (B \ A).card + 1 :=
    (card_le_card bound).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  change (compressList K L).card + A.card ≤ B.card + 1
  have sum := card_sdiff_add_card_eq_card sub
  omega

theorem compressList_spec :
    (compressList K L).card ≤ L.toFinset.card ∧
    (∀ c ∈ compressList K L, c ∈ K) ∧
    ∀ a ∈ L.toFinset, ∀ b ∈ L.toFinset, a * b⁻¹ ∈ K →
      ∃ c ∈ compressList K L, ∃ d ∈ compressList K L, c * d⁻¹ = a * b⁻¹ := by
  refine ⟨card_image_le,?_,?_⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    exact (anchor_spec K L (List.mem_toFinset.mp ha)).2
  intro a ha b hb h
  exact ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,quotient_kept K L h⟩

end Executable

/-- Restrict any finite set of addresses without losing a single
within-subgroup comparison. No normality or finiteness of the group
is assumed. -/
theorem compress (K : Subgroup M) (B : Finset M) :
    ∃ C : Finset M, C.card ≤ B.card ∧ (∀ c ∈ C, c ∈ K) ∧
      ∀ a ∈ B, ∀ b ∈ B, a * b⁻¹ ∈ K → ∃ c ∈ C, ∃ d ∈ C, c * d⁻¹ = a * b⁻¹ := by
  classical
  refine ⟨compressList K B.toList,?_⟩
  simpa only [Finset.toList_toFinset] using compressList_spec K B.toList

assert_kernel_only anchor_spec
assert_kernel_only quotient_kept
assert_kernel_only anchor_iff
assert_kernel_only compress_saving
assert_kernel_only compressList_spec
assert_kernel_only compress

end TetraStereo.Combinatorics.RingBoundary.Flex
