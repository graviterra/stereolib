import TetraStereo.Combinatorics.UniversalCellMerges

/-!
# One finite set of genuine barriers for all real endpoints

Every finite path infimum either equals the larger endpoint energy
or belongs to the computed finite set below. No algebraicity of the
endpoints, compactness, or existence of a minimizing path is assumed.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open Energy Set Polynomial

variable {α : Type} (D : Formula α) (p : Potential α) (x y : α → ℝ)

theorem jump_iff (m : ℝ) :
    Jump (below D p) x y m ↔
      (ceilings D p x y).Nonempty ∧ max (p.val x) (p.val y) < m ∧ m = barrier D p x y := by
  constructor
  · rintro ⟨⟨a,ha,hx,hy⟩,cut⟩
    have ne : (ceilings D p x y).Nonempty := ⟨m+1,(cut _).2 (lt_add_one m)⟩
    have lower : m ∈ lowerBounds (ceilings D p x y) := fun t => (cut t).1
    refine ⟨ne,(max_le hx.2 hy.2).trans_lt ha,le_antisymm (le_csInf ne lower) ?_⟩
    by_contra! h
    obtain ⟨t,ht,ht'⟩ := exists_between h
    exact ht'.not_ge (csInf_le (s := ceilings D p x y) ⟨_,lower⟩ ((cut t).2 ht))
  rintro ⟨ne,h,rfl⟩
  obtain ⟨a,ha⟩ := ne
  have bdd : BddBelow (ceilings D p x y) := ⟨p.val x,fun _ ht => (JoinedIn.source_mem ht).2⟩
  have hx := (JoinedIn.source_mem ha).1
  have hy := (JoinedIn.target_mem ha).1
  refine ⟨⟨_,h,⟨hx,le_max_left _ _⟩,⟨hy,le_max_right _ _⟩⟩,
    fun t => ⟨fun ht => csInf_le bdd ht,fun ht => ?_⟩⟩
  obtain ⟨s,hs,hst⟩ := exists_lt_of_csInf_lt (s := ceilings D p x y) ⟨a,ha⟩ ht
  exact JoinedIn.mono hs (sublevel_mono hst.le)

variable [DecidableEq α] (xs : List α)

def heights := Merges.catalogue xs (levelFamily D p)

theorem levels_eq : Merges.level (levelFamily D p) = below D p :=
  funext fun a => (Param.level_fibre D p a).symm

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem heights_eq : ray (heights D p xs) = jumps (below D p) := by
  rw [heights,Merges.catalogue_eq _ _ full,levels_eq]

theorem heights_iff (m : ℝ) :
    m ∈ ray (heights D p xs) ↔ ∃ u v, (ceilings D p u v).Nonempty ∧
      max (p.val u) (p.val v) < m ∧ m = barrier D p u v := by
  simp only [heights_eq D p xs full,jumps,mem_setOf_eq,jump_iff]

theorem finite_landscape :
    let F := heights D p xs
    let P := cutPolynomial F
    (ray F).Finite ∧ (ray F).ncard ≤ cutBound () F ∧ P ≠ 0 ∧
      P.natDegree ≤ cutBound () F ∧ ∀ m ∈ ray F, aeval m P = 0 ∧ IsAlgebraic ℚ m := by
  have mono : Monotone (Merges.level (levelFamily D p)) := by
    rw [levels_eq]
    exact fun _ _ h => sublevel_mono h
  simp only [heights,Merges.catalogue_eq xs _ full]
  exact Merges.catalogue_finite xs _ full mono

theorem barrier_dichotomy (ne : (ceilings D p x y).Nonempty) :
    let m := barrier D p x y
    m = max (p.val x) (p.val y) ∨
      (max (p.val x) (p.val y) < m ∧ m ∈ ray (heights D p xs) ∧ IsAlgebraic ℚ m) := by
  have bd : max (p.val x) (p.val y) ≤ barrier D p x y := by
    apply le_csInf ne
    exact fun _ h => max_le (JoinedIn.source_mem h).2 (JoinedIn.target_mem h).2
  rcases bd.eq_or_lt with h|h
  · exact Or.inl h.symm
  have hm := (heights_iff D p xs full _).mpr ⟨x,y,ne,h,rfl⟩
  exact Or.inr ⟨h,hm,((finite_landscape D p xs full).2.2.2.2 _ hm).2⟩

assert_kernel_only jump_iff
assert_kernel_only heights_iff
assert_kernel_only finite_landscape
assert_kernel_only barrier_dichotomy
end TetraStereo.Combinatorics.Universal.Cell
