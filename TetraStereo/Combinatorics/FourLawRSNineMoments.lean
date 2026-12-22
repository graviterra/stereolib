import TetraStereo.KernelOnly
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A triangle with few completions forces a one-mark exchange

Only binary containment counts are used. Unlike the signed distance table,
the proof uses two integer-valued cubics in the size of the intersection.
-/

namespace TetraStereo.Four.Nine
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- A small integer obstruction. The overlap variable i ranges from zero to six.
The first cubic has values 0,2,1,0,2,10,27. The second, after clearing a
factor of two, has values -6,0,1,0,0,4,15. Together their identities rule
out an empty opposite layer of overlap five. -/
theorem overlap_five (x y : ℕ → ℕ)
    (h : ∀ j ≤ 3, (∑ i ∈ range 7, x i * i.choose j) =
      ∑ i ∈ range 7, y i * i.choose j)
    (small : (∑ i ∈ range 7, y i) ≤ 14) (present : 1 ≤ x 6) (absent : y 6 = 0) :
    0 < y 5 := by
  by_contra! no
  have hz : y 5 = 0 := Nat.eq_zero_of_le_zero no
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  norm_num [sum_range_succ, Nat.choose] at h0 h1 h2 h3 small
  have p : 2*x 1 + x 2 + 2*x 4 + 10*x 5 + 27*x 6 =
      2*y 1 + y 2 + 2*y 4 + 10*y 5 + 27*y 6 := by
    linarith only [h1,h2,h3]
  have q : x 2 + 4*x 5 + 15*x 6 + 6*y 0 = y 2 + 4*y 5 + 15*y 6 + 6*x 0 := by
    linarith only [h0,h1,h2,h3]
  have bound : x 2 + y 2 + 10*x 5 + 27*x 6 ≤ 28 := by
    omega
  clear * - bound q present absent hz
  omega

variable {α : Type*} [DecidableEq α]

/-- Presentations containing a fixed set of sites. -/
def through (X : Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  X.filter (fun B => T ⊆ B)

/-- The oriented containment condition after aligning the two colors. -/
def Matched (X Y : Finset (Finset α)) : Prop :=
  ∀ D : Finset α, D.card ≤ 6 → (through X D).card = (through Y D).card

/-- Count presentations whose overlap with the free marks P is exactly i. -/
def layer (X : Finset (Finset α)) (P : Finset α) (i : ℕ) :=
  (X.filter (fun B => (P ∩ B).card = i)).card

theorem layer_sum (X : Finset (Finset α)) {P : Finset α} (sz : P.card = 6)
    (f : ℕ → ℕ) :
    (∑ i ∈ range 7, layer X P i * f i) = ∑ B ∈ X, f (P ∩ B).card := by
  have hm : ∀ B ∈ X, (P ∩ B).card ∈ range 7 := by
    intro B _
    have h := card_le_card (inter_subset_left (s₁ := P) (s₂ := B))
    rw [mem_range]
    omega
  simpa only [layer, sum_const, Nat.nsmul_eq_mul] using
    (sum_fiberwise_of_maps_to' (g := fun B => (P ∩ B).card) hm f)

theorem sum_moment (X : Finset (Finset α)) (T P : Finset α) (j : ℕ) :
    (∑ B ∈ through X T, (P ∩ B).card.choose j) =
      ∑ D ∈ P.powersetCard j, (through X (T ∪ D)).card := by
  have count (B : Finset α) : (P ∩ B).card.choose j =
      ∑ D ∈ P.powersetCard j, if D ⊆ B then 1 else 0 := by
    have he : (P ∩ B).powersetCard j = (P.powersetCard j).filter (fun D => D ⊆ B) := by
      ext D
      simp only [mem_powersetCard, subset_inter_iff, mem_filter]
      tauto
    rw [← card_powersetCard, he]
    simp
  simp_rw [count]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  have eq : through (through X T) D = through X (T ∪ D) := by
    ext B
    simp [through,union_subset_iff,and_assoc]
  rw [← eq]
  simp [through]

variable {X Y : Finset (Finset α)} {T P A : Finset α}

/-- The j-th binomial overlap moment is determined for j≤3 by the six-site
containment data after restricting to a fixed triangle. -/
theorem matched_moment (match6 : Matched X Y) (tri : T.card = 3) (sz : P.card = 6)
    (j : ℕ) (hj : j ≤ 3) :
    (∑ i ∈ range 7, layer (through X T) P i * i.choose j) =
      ∑ i ∈ range 7, layer (through Y T) P i * i.choose j := by
  rw [layer_sum _ sz, layer_sum _ sz, sum_moment, sum_moment]
  refine sum_congr rfl fun D hD => match6 _ ?_
  have hc := (mem_powersetCard.mp hD).2
  have h := card_union_le T D
  omega

/-- Fourteen or fewer presentations through a fixed marked triangle force a
neighbor of each presentation on the opposite side, still through the triangle.
The proof does not need an upper bound on the neighbor degree. -/
theorem small_slice (match6 : Matched X Y) (hA : A ∈ X) (hnot : A ∉ Y)
    (ha : A.card = 9) (hy : ∀ B ∈ Y, B.card = 9) (tri : T.card = 3)
    (sub : T ⊆ A) (small : (through X T).card ≤ 14) :
    ∃ B ∈ Y, T ⊆ B ∧ (A ∩ B).card = 8 := by
  let P := A \ T
  have hp : P.card = 6 := by rw [show P = A \ T from rfl, card_sdiff_of_subset sub,ha,tri]
  have smallY : (∑ i ∈ range 7, layer (through Y T) P i) ≤ 14 := by
    have e := layer_sum (through Y T) hp (fun _ => 1)
    rw [match6 T (by omega)] at small
    simpa using (show _ ≤ 14 from e.trans_le (by simpa using small))
  have present : 1 ≤ layer (through X T) P 6 := by
    refine card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_filter.mpr ⟨hA,sub⟩, ?_⟩⟩
    rwa [inter_eq_left.mpr (show P ⊆ A from sdiff_subset)]
  have absent : layer (through Y T) P 6 = 0 := by
    rw [layer, card_eq_zero]
    refine eq_empty_of_forall_notMem fun B hB => ?_
    obtain ⟨hB,hc⟩ := mem_filter.mp hB
    obtain ⟨hY,ht⟩ := mem_filter.mp hB
    have hs : P ⊆ B := inter_eq_left.mp
      (eq_of_subset_of_card_le inter_subset_left (by omega))
    have s : A ⊆ B := by
      rw [← union_sdiff_of_subset sub]
      exact union_subset ht hs
    exact hnot ((eq_of_subset_of_card_le s (by rw [hy _ hY,ha])).symm ▸ hY)
  have pos := overlap_five _ _ (matched_moment match6 tri hp) smallY present absent
  obtain ⟨B,hB⟩ := card_pos.mp pos
  obtain ⟨hB,hc⟩ := mem_filter.mp hB
  obtain ⟨hY,ht⟩ := mem_filter.mp hB
  refine ⟨B,hY,ht,?_⟩
  have e : (A ∩ B) \ T = P ∩ B := by
    ext i
    simp only [P, mem_sdiff, mem_inter]
    tauto
  rw [← e, card_sdiff_of_subset (subset_inter sub ht)] at hc
  omega

assert_kernel_only small_slice
assert_kernel_only overlap_five
assert_kernel_only matched_moment

end
end TetraStereo.Four.Nine
