import TetraStereo.Replication.AuxiliaryGrid
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
The same finite set of labels supports every bit pattern. The lower
bound allows the auxiliary points to be moved anywhere in the space.
-/
noncomputable section
namespace Replication.Auxiliary
open Finset

variable {k m : ℕ}

def gridPoints (k m : ℕ) : Finset (Ambient k) :=
  univ.image (fun a : Fin k × Fin (2*m) × Bool =>
    leaf (some a.1) (Real.sqrt a.2.1.val) a.2.2)

def heightPoints (k m : ℕ) : Finset (Ambient k) :=
  univ.image (fun a : Fin (k*(2*m)+2) × Bool =>
    leaf none (-(a.1.val : ℝ)) a.2)

def labels (k m : ℕ) : Finset (Ambient k) :=
  insert 0 (insert (tip _) (gridPoints k m ∪ heightPoints k m))

theorem labels_card (k m : ℕ) : (labels k m).card ≤ 8*k*m+6 := by
  have h1 : (gridPoints k m).card ≤ k*(2*m*2) := by
    unfold gridPoints
    exact card_image_le.trans (by simp [Fintype.card_prod])
  have h2 : (heightPoints k m).card ≤ (k*(2*m)+2)*2 := by
    unfold heightPoints
    exact card_image_le.trans (by simp [Fintype.card_prod])
  unfold labels
  have h3 := (card_union_le _ _).trans (Nat.add_le_add h1 h2)
  refine (card_insert_le _ _).trans ?_
  have h4 := card_insert_le (tip _) (gridPoints k m ∪ heightPoints k m)
  nlinarith

theorem panel_subset {u : Fin k → ℕ} (hu : ∀ i, u i < 2*m) {b : ℕ} (hb : b ≤ 1)
    (s : Option (Fin k) → Bool) : panel (query u b) s ⊆ (labels k m : Set (Ambient k)) := by
  rintro p (rfl | ⟨i, rfl⟩)
  · exact mem_insert_of_mem (mem_insert_self _ _)
  refine mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr ?_))
  cases i with
  | none =>
      have hsum : ∑ i, u i ≤ k*(2*m) := by
        simpa using sum_le_sum (s := univ) (fun i _ => (hu i).le)
      let h : Fin (k*(2*m)+2) := ⟨(∑ i, u i) + b, by omega⟩
      refine Or.inr (mem_image.mpr ⟨(h, s none), mem_univ _, ?_⟩)
      simp [query, h, sub_eq_add_neg, add_comm]
  | some i =>
      exact Or.inl (mem_image.mpr ⟨(i, ⟨u i, hu i⟩, s (some i)), mem_univ _, rfl⟩)

def supplied (B : Finset (Cell k m)) : Finset (Ambient k) := B.image tangent

theorem supplied_realizes (B : Finset (Cell k m)) : realizes B (supplied B) := by
  simpa [supplied] using tangent_realizes B

theorem supplied_card (B : Finset (Cell k m)) : (supplied B).card = B.card :=
  le_antisymm card_image_le (cost_lower (supplied_realizes B))

private def region (k : ℕ) : Set (Ambient k) :=
  {p | p.1 none = -1 ∧ 0 < p.2}

private theorem in_region (hk : 0 < k) (B : Finset (Cell k m)) :
    convexHull ℝ (supplied B : Set (Ambient k)) ⊆ region k := by
  apply convexHull_min
  · intro p hp
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    refine ⟨rfl, ?_⟩
    haveI : NeZero k := ⟨hk.ne'⟩
    exact sum_pos (s := univ) (fun i _ => Nat.cast_pos.mpr (show 0 < level a i by
      unfold level
      omega)) univ_nonempty
  · intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx, hx'⟩
    rcases hy with ⟨hy, hy'⟩
    simp only [region, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy]
    constructor
    · linarith
    · rcases ha.eq_or_lt with hz | hp
      · subst a
        simp at hab
        simpa [hab] using hy'
      · exact add_pos_of_pos_of_nonneg (mul_pos hp hx') (mul_nonneg hb hy'.le)

/-- Validity of the shelling, including the origin and all signed labels. -/
theorem labels_outside (hk : 0 < k) (B : Finset (Cell k m)) :
    Disjoint (labels k m : Set (Ambient k)) (convexHull ℝ (supplied B : Set (Ambient k))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hh := in_region hk B hq
  change p ∈ labels k m at hp
  simp only [labels, gridPoints, heightPoints, mem_insert, mem_union, mem_image,
    mem_univ, true_and] at hp
  rcases hp with rfl | rfl | ⟨⟨i, j, b⟩, rfl⟩ | ⟨⟨n, b⟩, rfl⟩
  · simp [region] at hh
  · simp [region, tip] at hh
  · simp [region, leaf] at hh
  · cases b <;> norm_num [region, leaf, sign] at hh
    exact (Nat.cast_nonneg n.val).not_gt hh

/-- Agreement only on queries asking whether the origin is generated. -/
def agrees (X Q R : Set (Ambient k)) : Prop :=
  ∀ A ⊆ X, ((0 : Ambient k) ∈ convexHull ℝ (A ∪ Q) ↔
    (0 : Ambient k) ∈ convexHull ℝ (A ∪ R))

theorem transfer {B : Finset (Cell k m)} {R : Set (Ambient k)}
    (h : agrees (k := k) (labels k m) (supplied B) R) : realizes B R := by
  intro u hu b hb
  rw [← supplied_realizes B u hu b hb]
  exact exists_congr fun s => (h _ (panel_subset hu hb s)).symm

/-- Equality of all root answers already forces the full point count. -/
theorem fixed_labels_cost (hk : 0 < k) (B : Finset (Cell k m)) :
    Disjoint (labels k m : Set (Ambient k)) (convexHull ℝ (supplied B : Set (Ambient k))) ∧
    (supplied B).card = B.card ∧
    ∀ R : Finset (Ambient k), agrees (k := k) (labels k m) (supplied B) R → B.card ≤ R.card :=
  ⟨labels_outside hk B, supplied_card B, fun _ h => cost_lower (transfer h)⟩

theorem full_grid_cost {R : Finset (Ambient k)}
    (h : agrees (k := k) (labels k m) (supplied (univ : Finset (Cell k m))) R) :
    m ^ k ≤ R.card := by
  simpa [Cell, Fintype.card_fun] using cost_lower (transfer h)

theorem distinguish {B D : Finset (Cell k m)}
    (h : agrees (k := k) (labels k m) (supplied B) (supplied D)) : B = D := by
  have hB := transfer h
  have hD := supplied_realizes D
  have exact_bit (a : Cell k m) (E : Finset (Cell k m)) (hh : realizes E (supplied D)) :
      detected (query (level a) 0) (supplied D) ↔ a ∈ E := by
    have bound (i : Fin k) : level a i < 2*m := by unfold level; omega
    rw [hh _ bound 0 (by decide)]
    constructor
    · rintro ⟨_, c, hc, eq⟩
      have ac : a = c := by
        funext i
        have hei := congrFun eq i
        unfold level at hei
        exact Fin.ext (by omega)
      exact ac.symm ▸ hc
    · exact fun ha => ⟨rfl, a, ha, rfl⟩
  exact Finset.ext fun a => (exact_bit a B hB).symm.trans (exact_bit a D hD)

#print axioms labels_card
#print axioms panel_subset
#print axioms fixed_labels_cost
#print axioms full_grid_cost
#print axioms distinguish

end Replication.Auxiliary
