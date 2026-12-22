import TetraStereo.Replication.DelayTriangleStep
import Mathlib.Data.Fintype.BigOperators

/-! # Paying for activations on one row -/
noncomputable section
namespace Replication.GraphMargin.Activation
open Finset
open scoped Classical

variable {I W : Type*} [Fintype I] [Fintype W]

def wins (g : I → W → ℝ) (i : I) := univ.filter (fun w => 0 < g i w)

/-- Row charges are paid from the opposite positions already used. -/
structure Row (g : I → W → ℝ) (i : I) (c : I → ℕ) (E : I → Finset W) : Prop where
  diag : c i = 0
  empty : E i = ∅
  sub : ∀ j, E j ⊆ wins g j
  pay : ∀ S ⊆ wins g i, S.card ≤ ∑ j, c j →
    (∑ w ∈ S, g i w) + (∑ j, ∑ w ∈ E j, g i w) ≤ 0

variable {g : I → W → ℝ} {i j : I} {c : I → ℕ} {E : I → Finset W}

omit [Fintype I] in
theorem wins_mem {w : W} : w ∈ wins g i ↔ 0 < g i w := by simp [wins]

theorem partition (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) :
    ∑ i, (wins g i).card ≤ Fintype.card W := by
  simp only [wins, card_eq_sum_ones, sum_filter]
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

private theorem total (win : 0 < ∑ w, g i w)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k)
    (ls : ∀ k, E k ⊆ wins g k) (z : E i = ∅) :
    0 < (∑ w ∈ wins g i, g i w) + ∑ k, ∑ w ∈ E k, g i w := by
  classical
  have eq (k) : (∑ w ∈ E k, g i w) = ∑ w, if w ∈ E k then g i w else 0 := by
    rw [← sum_filter,show univ.filter (fun w => w ∈ E k) = E k by ext; simp]
  apply win.trans_le
  simp only [wins,sum_filter,eq]
  rw [sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  by_cases h : ∃ k, w ∈ E k
  · obtain ⟨k,hk⟩ := h
    have neg : g i w ≤ 0 := le_of_not_gt fun u => by
      have e := single i k w u (wins_mem.mp (ls k hk))
      rw [← e,z] at hk
      simp at hk
    rw [sum_eq_single k,if_pos hk,if_neg (not_lt.mpr neg),zero_add]
    · intro l _ hl
      exact if_neg fun h => hl (single l k w (wins_mem.mp (ls l h)) (wins_mem.mp (ls k hk)))
    · simp
  · push Not at h
    simp only [if_neg (h _),sum_const_zero,add_zero]
    split <;> simp_all only [le_refl,not_lt]

theorem Row.room (r : Row g i c E) (win : 0 < ∑ w, g i w)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) :
    1 + (∑ k, c k) ≤ (wins g i).card := by
  by_contra! h
  exact (total win single r.sub r.empty).not_ge (r.pay _ (Subset.refl _) (by omega))

theorem Row.initial (g : I → W → ℝ) (i : I) :
    Row g i (fun _ => 0) (fun _ => ∅) := by
  refine ⟨rfl,rfl,fun _ => empty_subset _,fun S _ h => ?_⟩
  have e : S = ∅ := card_eq_zero.mp (by simpa using h)
  simp [e]

variable [DecidableEq I] [DecidableEq W]

theorem Row.free (r : Row g i c E) (win : 0 < ∑ w, g i w)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) {T : Finset W}
    (sub : T ⊆ wins g i) (num : T.card ≤ ∑ k, c k) (ne : i ≠ j) :
    0 < (∑ w ∈ wins g i \ T, g i w) + ∑ w ∈ wins g j \ E j, g i w := by
  let L := fun k => if k = j then wins g j else E k
  have ls (k) : L k ⊆ wins g k := by
    by_cases h : k = j
    · subst k; simp [L]
    · simpa [L,h] using r.sub k
  have z : L i = ∅ := by simp [L,ne,r.empty]
  have pos := total win single ls z
  have split : (∑ k, ∑ w ∈ L k, g i w) =
      (∑ k, ∑ w ∈ E k, g i w) + ∑ w ∈ wins g j \ E j, g i w := by
    rw [← add_sum_erase _ (fun k => ∑ w ∈ L k, g i w) (mem_univ j),
      ← add_sum_erase _ (fun k => ∑ w ∈ E k, g i w) (mem_univ j)]
    have eq : (∑ k ∈ univ.erase j, ∑ w ∈ L k, g i w) =
        ∑ k ∈ univ.erase j, ∑ w ∈ E k, g i w :=
      sum_congr rfl fun k h => by simp only [L, if_neg (mem_erase.mp h).1]
    rw [eq,show L j = wins g j by simp [L]]
    linarith [sum_sdiff (f := g i) (r.sub j)]
  linarith [sum_sdiff (f := g i) sub,r.pay T sub num]

omit [DecidableEq W] in
theorem sum_update (j : I) (c : I → ℕ) (a : ℕ) :
    ∑ k, Function.update c j (c j + a) k = (∑ k, c k) + a := by
  rw [← add_sum_erase _ (Function.update c j (c j + a)) (mem_univ j),
    ← add_sum_erase _ c (mem_univ j),Function.update_self]
  have eq : ∑ k ∈ univ.erase j, Function.update c j (c j + a) k =
      ∑ k ∈ univ.erase j, c k :=
    sum_congr rfl fun k h => Function.update_of_ne (mem_erase.mp h).1 _ _
  rw [eq]; omega

theorem Row.add (r : Row g i c E) (ne : i ≠ j)
    {T V : Finset W} {a : ℕ} (num : T.card ≤ ∑ k, c k) (hv : V ⊆ wins g j \ E j)
    (pay : Pays (wins g i \ T) (g i) a V) :
    Row g i (Function.update c j (c j + a)) (Function.update E j (E j ∪ V)) := by
  have dis : Disjoint (E j) V := disjoint_left.mpr fun w h m => (mem_sdiff.mp (hv m)).2 h
  refine ⟨by simp [ne,r.diag],by simp [ne,r.empty],?_,?_⟩
  · intro k
    by_cases h : k = j
    · subst k
      simp only [Function.update_self]
      exact union_subset (r.sub j) (hv.trans sdiff_subset)
    · simpa [h] using r.sub k
  intro S hs hc
  rw [sum_update] at hc
  have losses : (∑ k, ∑ w ∈ Function.update E j (E j ∪ V) k, g i w) =
      (∑ k, ∑ w ∈ E k, g i w) + ∑ w ∈ V, g i w := by
    rw [← add_sum_erase _ (fun k => ∑ w ∈ Function.update E j (E j ∪ V) k, g i w) (mem_univ j),
      ← add_sum_erase _ (fun k => ∑ w ∈ E k, g i w) (mem_univ j)]
    have eq : (∑ k ∈ univ.erase j, ∑ w ∈ Function.update E j (E j ∪ V) k, g i w) =
        ∑ k ∈ univ.erase j, ∑ w ∈ E k, g i w :=
      sum_congr rfl fun k h => by rw [Function.update_of_ne (mem_erase.mp h).1]
    rw [eq, Function.update_self, sum_union dis]; linarith
  have le : S.card - (∑ k, c k) ≤ (S \ T).card := by
    have h := card_sdiff_add_card_inter S T
    have b : (S ∩ T).card ≤ T.card := card_le_card inter_subset_right
    omega
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq le
  have sub : A ⊆ S := ha.trans sdiff_subset
  have n : (S \ A).card ≤ ∑ k, c k := by rw [card_sdiff_of_subset sub]; omega
  have p := pay A (ha.trans (sdiff_subset_sdiff hs (Subset.refl T))) (by omega)
  rw [losses]
  linarith [r.pay _ (sdiff_subset.trans hs) n,sum_sdiff (f := g i) sub]

#print axioms Row.free
#print axioms Row.room
#print axioms Row.add
end Replication.GraphMargin.Activation
