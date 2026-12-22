import TetraStereo.Replication.AuxiliaryLabels
import Mathlib.Analysis.Convex.Join

/-!
A single placement supports an exponential family of convex geometries
with exact auxiliary cost, when the labelled placement is held fixed.
-/
noncomputable section
namespace Replication.Auxiliary
open Finset

variable {k m : ℕ}

abbrev Rule (k : ℕ) := Set (Ambient k) → Set (Ambient k)

def shell (X Q : Set (Ambient k)) : Rule k :=
  fun A => X ∩ convexHull ℝ (A ∪ Q)

/-- Closure and anti-exchange on the subsets of the finite ground set. -/
structure Geometry (X : Finset (Ambient k)) (c : Rule k) : Prop where
  ground : ∀ A, c A ⊆ X
  empty : c ∅ = ∅
  extensive : ∀ A ⊆ (X : Set (Ambient k)), A ⊆ c A
  monotone : Monotone c
  idem : ∀ A, c (c A) = c A
  exchange : ∀ A x y, x ∉ c A → y ∉ c A →
    x ∈ c (insert y A) → y ∈ c (insert x A) → x = y

private theorem hull_exchange {S : Set (Ambient k)} {x y : Ambient k}
    (hx : x ∉ convexHull ℝ S) (hxy : x ∈ convexHull ℝ (insert y S))
    (hyx : y ∈ convexHull ℝ (insert x S)) : x = y := by
  rcases S.eq_empty_or_nonempty with hz | hs
  · subst S
    simpa using hxy
  rw [convexHull_insert hs, convexJoin_singleton_left] at hxy hyx
  obtain ⟨t, ht, a, b, ha, hb, hab, hx'⟩ := Set.mem_iUnion₂.mp hxy
  obtain ⟨u, hu, c, d, _, hd, hcd, hy'⟩ := Set.mem_iUnion₂.mp hyx
  rcases hb.eq_or_lt with hz | hb'
  · subst b
    simp at hab
    simpa [hab] using hx'.symm
  obtain ⟨z, hz, he⟩ := (convex_convexHull ℝ S).exists_mem_add_smul_eq hu ht
    (mul_nonneg ha hd) hb
  have pos : 0 < a*d+b := add_pos_of_nonneg_of_pos (mul_nonneg ha hd) hb'
  have hre : (a*d+b) • z = (a*d+b) • x := by
    rw [he, show a*d+b = 1-a*c by nlinarith, sub_smul, one_smul, eq_sub_iff_add_eq,
      add_comm, ← add_assoc, mul_smul, mul_smul, ← smul_add, hy']
    exact hx'
  have zeq := smul_right_injective (Ambient k) pos.ne' hre
  exact (hx (zeq ▸ hz)).elim

theorem shell_geometry (X : Finset (Ambient k)) (Q : Set (Ambient k))
    (hq : Disjoint (X : Set (Ambient k)) (convexHull ℝ Q)) :
    Geometry X (shell X Q) where
  ground := fun _ _ hx => hx.1
  empty := by simpa [shell] using Set.disjoint_iff_inter_eq_empty.mp hq
  extensive := fun _ hA _ ha => ⟨hA ha, subset_convexHull ℝ _ (Or.inl ha)⟩
  monotone := fun _ _ h _ hx =>
    ⟨hx.1, convexHull_mono (Set.union_subset_union_left Q h) hx.2⟩
  idem := by
    intro A
    apply Set.Subset.antisymm
    · have sub : shell (k := k) X Q A ∪ Q ⊆ convexHull ℝ (A ∪ Q) := by
        rintro _ (hy | hy)
        · exact hy.2
        · exact subset_convexHull ℝ _ (Or.inr hy)
      exact fun _ hx => ⟨hx.1, convexHull_min sub (convex_convexHull ℝ _) hx.2⟩
    · exact fun _ hx => ⟨hx.1, subset_convexHull ℝ _ (Or.inl hx)⟩
  exchange := by
    intro A x y hx _ hxy hyx
    apply hull_exchange (S := A ∪ Q) (fun h => hx ⟨hxy.1, h⟩)
    · simpa [Set.insert_union] using hxy.2
    · simpa [Set.insert_union] using hyx.2

def closureFor (B : Finset (Cell k m)) : Rule k :=
  shell (k := k) (labels k m) (supplied B)

theorem valid (hk : 0 < k) (B : Finset (Cell k m)) :
    Geometry (labels k m) (closureFor B) :=
  shell_geometry _ _ (labels_outside hk B)

def sameOn (X : Set (Ambient k)) (c d : Rule k) : Prop :=
  ∀ A ⊆ X, c A = d A

theorem same_implies_agreement {Q R : Set (Ambient k)}
    (h : sameOn (k := k) (labels k m) (shell (labels k m) Q) (shell (labels k m) R)) :
    agrees (k := k) (labels k m) Q R := by
  intro A hA
  have hz : (0 : Ambient k) ∈ labels k m := mem_insert_self _ _
  simpa [shell, hz] using Set.ext_iff.mp (h A hA) (0 : Ambient k)

/-- Any two distinct assignments disagree on an actual subset of the labels. -/
theorem shell_injective {B D : Finset (Cell k m)}
    (h : sameOn (k := k) (labels k m) (closureFor B) (closureFor D)) :
    B = D :=
  distinguish (same_implies_agreement h)

/-- The constraints restrict only the labels. Competing auxiliary points are arbitrary. -/
theorem exact_cost (hk : 0 < k) (B : Finset (Cell k m)) :
    Geometry (labels k m) (closureFor B) ∧
    IsLeast {r : ℕ | ∃ R : Finset (Ambient k), R.card = r ∧
      sameOn (k := k) (labels k m) (closureFor B) (shell (k := k) (labels k m) R)}
      B.card := by
  refine ⟨valid hk B, ⟨supplied B, supplied_card B, fun _ _ => rfl⟩, ?_⟩
  rintro r ⟨R, rfl, he⟩
  exact cost_lower (transfer (same_implies_agreement he))

/-- An explicit finite family, counted without quotienting by relabelling. -/
theorem family_size (k m : ℕ) :
    ∃ F : Finset (Rule k), F.card = 2 ^ (m ^ k) ∧
      ∀ c, c ∈ F ↔ ∃ B : Finset (Cell k m), closureFor B = c := by
  classical
  have hin : Function.Injective (closureFor (k := k) (m := m)) :=
    fun _ _ h => shell_injective (fun A _ => congrFun h A)
  refine ⟨univ.image (closureFor (k := k) (m := m)), ?_, ?_⟩
  · rw [card_image_of_injective _ hin]
    simp [Fintype.card_finset, Cell]
  · simp

#print axioms shell_geometry
#print axioms valid
#print axioms shell_injective
#print axioms exact_cost
#print axioms family_size

end Replication.Auxiliary
