import TetraStereo.Replication.TangentWitness
import Mathlib.Data.Fintype.Pi

/-!
Graviterra. A rational grid of single membership questions in dimension k + 1.
The labels are fixed in advance. Each selected center adds one tangent point.
-/
noncomputable section
namespace Replication.Tangent
open Finset

abbrev Cell (k m : ℕ) := Fin k → Fin m

variable {k m : ℕ}

def legal (m : ℕ) (u : Idx k) := ∀ i, 1 ≤ u i ∧ u i ≤ 3*m

def level (a : Cell k m) (i : Fin k) := 3 * (a i).val + 2

theorem level_injective : Function.Injective (level (k := k) (m := m)) := by
  intro a b h
  funext i
  apply Fin.ext
  have he := congrFun h i
  unfold level at he
  omega

theorem bounds (a : Cell k m) (i : Fin k) :
    2 ≤ level a i ∧ level a i < 3*m := by unfold level; omega

theorem valid (a : Cell k m) : legal m (level a) := by
  intro i
  have := bounds a i
  omega

def norm (a : Cell k m) : ℝ := 2 + ∑ i, (level a i : ℝ)

theorem norm_pos (a : Cell k m) : 0 < norm a := by unfold norm; positivity

def tangent (a : Cell k m) : Pt k :=
  (fun i => (-1 / (level a i : ℝ)) / norm a, 2 / norm a)

theorem tangent_neg (a : Cell k m) (i : Fin k) : (tangent a).1 i < 0 := by
  have hp : 0 < (level a i : ℝ) := Nat.cast_pos.mpr (by have := bounds a i; omega)
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hp) (norm_pos a)

theorem distance_identity (a : Cell k m) (u : Idx k) :
    (1 - score u (tangent a)) * norm a =
      ∑ i, ((u i : ℝ) - level a i)^2 / level a i := by
  have den := (norm_pos a).ne'
  have item (i : Fin k) : ((u i : ℝ) - level a i)^2 / level a i =
      (level a i : ℝ) - 2 * u i -
      (u i : ℝ)^2 * ((-1 / (level a i : ℝ)) / norm a) * norm a := by
    have hi : (level a i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by have := bounds a i; omega)).ne'
    field_simp
    ring
  simp only [item, sum_sub_distrib, ← sum_mul, ← mul_sum, score, tangent, height]
  have s : norm a = 2 + ∑ i, (level a i : ℝ) := rfl
  rw [sub_mul, add_mul, mul_assoc, div_mul_cancel₀ _ den]
  linarith

theorem detects (a : Cell k m) (u : Idx k) :
    1 ≤ score u (tangent a) ↔ u = level a := by
  have hd := distance_identity a u
  have h := norm_pos a
  constructor
  · intro hs
    have hn : (∑ i, ((u i : ℝ) - level a i)^2 / level a i) ≤ 0 := by
      rw [← hd]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) h.le
    funext i
    have hi : ((u i : ℝ) - level a i)^2 / level a i ≤ 0 :=
      (single_le_sum (f := fun j => ((u j : ℝ) - level a j)^2 / level a j)
        (fun _ _ => by positivity) (mem_univ i)).trans hn
    have hp : 0 < (level a i : ℝ) := Nat.cast_pos.mpr (by have := bounds a i; omega)
    have hz := (div_le_iff₀ hp).mp hi
    exact Nat.cast_injective (R := ℝ) (by nlinarith : (u i : ℝ) = level a i)
  · rintro rfl
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sum_const_zero] at hd
    nlinarith

def supplied (B : Finset (Cell k m)) : Finset (Pt k) := by
  classical
  exact B.image tangent

theorem supplied_hit (B : Finset (Cell k m)) (u : Idx k) (hu : legal m u) :
    hit u (supplied B : Set (Pt k)) ↔ ∃ a ∈ B, u = level a := by
  classical
  constructor
  · intro h
    obtain ⟨q,hq,hs⟩ := raw_witness h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    exact ⟨a,ha,(detects a u).mp hs⟩
  · rintro ⟨a,ha,eq⟩
    exact hit_of_cap (fun i => (hu i).1) (subset_convexHull ℝ _
      (show tangent a ∈ (supplied B : Set (Pt k)) from mem_image.mpr ⟨a,ha,rfl⟩))
      (fun i => (tangent_neg a i).le) ((detects a u).mpr eq)

theorem supplied_card (B : Finset (Cell k m)) : (supplied B).card = B.card := by
  classical
  apply card_image_of_injective
  intro a b he
  have h := (detects a (level a)).mpr rfl
  rw [he] at h
  exact level_injective ((detects b (level a)).mp h)

open scoped Classical in
def labels (k m : ℕ) : Finset (Pt k) :=
  insert 0 ((univ.image fun x : Fin k × Fin (3*m) => axis x.1 (x.2.val+1)) ∪
    (univ.image fun i : Fin (3*k*m+1) =>
      ((0, (1 + (i.val : ℝ))⁻¹) : Pt k)))

theorem labels_card (k m : ℕ) : (labels k m).card ≤ 6*k*m+2 := by
  classical
  unfold labels
  refine (card_insert_le _ _).trans ?_
  apply Nat.succ_le_succ
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
  nlinarith

theorem basis_subset {u : Idx k} (hu : legal m u) :
    basis u ⊆ (labels k m : Set (Pt k)) := by
  classical
  rintro p (rfl | ⟨i, rfl⟩)
  · exact mem_insert_self _ _
  have hi := hu i
  have hm : u i - 1 + 1 = u i := by omega
  exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr
    ⟨(i, ⟨u i - 1, by omega⟩), mem_univ _, by simp [hm]⟩))

theorem target_mem {u : Idx k} (hu : legal m u) : target u ∈ labels k m := by
  classical
  have hsum : ∑ i, u i ≤ k * (3*m) := by
    simpa using sum_le_sum (s := univ) (fun i _ => (hu i).2)
  let j : Fin (3*k*m+1) := ⟨∑ i, u i, by nlinarith⟩
  exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
    ⟨j, mem_univ _, by simp [target, height, j]⟩))

theorem hulls_disjoint (hk : 0 < k) (B : Finset (Cell k m)) :
    Disjoint (convexHull ℝ (labels k m : Set (Pt k)))
      (convexHull ℝ (supplied B : Set (Pt k))) := by
  classical
  let i : Fin k := ⟨0,hk⟩
  have h₁ : (labels k m : Set (Pt k)) ⊆ {p | 0 ≤ p.1 i} := by
    intro p hp
    change p ∈ labels k m at hp
    simp only [labels, mem_insert, mem_union, mem_image, mem_univ, true_and] at hp
    rcases hp with rfl | ⟨⟨j,t⟩, rfl⟩ | ⟨t,rfl⟩
    · simp
    · simp only [Set.mem_setOf_eq, axis]
      split <;> positivity
    · simp
  have h₂ : (supplied B : Set (Pt k)) ⊆ {p | p.1 i < 0} := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact tangent_neg a i
  have cv₁ : Convex ℝ {p : Pt k | 0 ≤ p.1 i} := by
    intro p hp q hq a b ha hb _
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have cv₂ : Convex ℝ {p : Pt k | p.1 i < 0} := by
    intro p hp q hq a b ha hb hab
    change p.1 i < 0 at hp
    change q.1 i < 0 at hq
    change a * p.1 i + b * q.1 i < 0
    rcases ha.eq_or_lt with hz | hpos
    · have he : b = 1 := by linarith
      simpa [← hz, he] using hq
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hpos hp)
        (mul_nonpos_of_nonneg_of_nonpos hb hq.le)
  rw [Set.disjoint_left]
  intro p hp hq
  exact (show p.1 i < 0 from convexHull_min h₂ cv₂ hq).not_ge (convexHull_min h₁ cv₁ hp)

#print axioms distance_identity
#print axioms detects
#print axioms supplied_hit
#print axioms supplied_card
#print axioms labels_card
#print axioms basis_subset
#print axioms target_mem
#print axioms hulls_disjoint

end Replication.Tangent
