import TetraStereo.Combinatorics.ProjectedConnectivity

/-! # All viewing directions for rings and other graphs without cut vertices

Each shore of a separator in the square of a graph has its own boundary
in the original graph. Both boundaries separate the original graph and
they are disjoint. This doubles any lower bound on separator size.
In dimension three the resulting four-vertex bound suffices for recovery
of depth from incident Gram data under the transversality hypothesis.
-/

namespace TetraStereo.Combinatorics.ProjectedRing

open Finset ProjectedTurns ProjectedConnectivity TwoColourSeparation

variable {V : Type*} {adj : V → V → Prop} {D : Finset V} {side : V → Bool}

private noncomputable def boundary (adj : V → V → Prop) (D : Finset V)
    (side : V → Bool) (bit : Bool) : Finset V := by
  classical
  exact D.filter (fun p => ∃ i, i ∉ D ∧ side i = bit ∧ adj p i)

private theorem mem_boundary {p : V} {bit : Bool} :
    p ∈ boundary adj D side bit ↔ p ∈ D ∧ ∃ i, i ∉ D ∧ side i = bit ∧ adj p i := by
  classical
  exact mem_filter

private theorem boundary_cut (symm : Symmetric adj) (cut : Separates (Square adj) D side)
    {a b : V} (ha : a ∉ D) (hb : b ∉ D) (diff : side a ≠ side b) :
    ∃ s, Separates adj (boundary adj D side (side a)) s := by
  classical
  let shore := fun i => i ∉ D ∧ side i = side a
  have closed (i j) (edge : adj i j) (hj : j ∉ boundary adj D side (side a))
      (hi : shore i) : shore j := by
    have outside : j ∉ D :=
      fun h => hj (mem_boundary.mpr ⟨h, i, hi.1, hi.2, symm edge⟩)
    exact ⟨outside, (cut.2.2 i j (.inl edge) hi.1 outside).symm.trans hi.2⟩
  refine ⟨fun i => decide (shore i), ⟨a, ?_, ?_⟩, ⟨b, ?_, ?_⟩, ?_⟩
  · exact fun h => ha (mem_boundary.mp h).1
  · exact decide_eq_true ⟨ha, rfl⟩
  · exact fun h => hb (mem_boundary.mp h).1
  · exact decide_eq_false (fun h => diff h.2.symm)
  · intro i j edge hi hj
    exact decide_eq_decide.mpr ⟨closed i j edge hj, closed j i (symm edge) hi⟩

/-- Every separator in the square contains two disjoint separators of
the original graph, one bounding each surviving shore. -/
theorem square_separator_double (symm : Symmetric adj) {k : ℕ}
    (lower : ∀ S s, Separates adj S s → k ≤ #S) (cut : Separates (Square adj) D side) :
    k + k ≤ #D := by
  classical
  obtain ⟨a, ha, sa⟩ := cut.1
  obtain ⟨b, hb, sb⟩ := cut.2.1
  have diff : side a ≠ side b := by simp [sa, sb]
  obtain ⟨s, left⟩ := boundary_cut symm cut ha hb diff
  obtain ⟨t, right⟩ := boundary_cut symm cut hb ha diff.symm
  let A := boundary adj D side (side a)
  let B := boundary adj D side (side b)
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨_, i, hi, si, pi⟩ := mem_boundary.mp hp
    obtain ⟨_, j, hj, sj, pj⟩ := mem_boundary.mp hq
    have eq := cut.2.2 i j (.inr ⟨p, pi, pj⟩) hi hj
    exact diff (si.symm.trans (eq.trans sj))
  have sub : A ∪ B ⊆ D := by
    intro p hp
    rcases mem_union.mp hp with h | h <;> exact (mem_boundary.mp h).1
  calc
    k + k ≤ #A + #B := Nat.add_le_add (lower _ s left) (lower _ t right)
    _ = #(A ∪ B) := (card_union_of_disjoint disj).symm
    _ ≤ #D := card_le_card sub

/-- Deleting any one vertex leaves a path between the two witnesses,
so every separator has at least two vertices. -/
theorem separator_two (reach : ∀ i j, Relation.ReflTransGen adj i j)
    (survives : SurvivesDeletion adj) (cut : Separates adj D side) : 2 ≤ #D := by
  obtain ⟨⟨a, ha, sa⟩, ⟨b, hb, sb⟩, keep⟩ := cut
  have hit {r : V → V → Prop} (sub : ∀ i j, r i j → adj i j)
      (path : Relation.ReflTransGen r a b) : ∃ i j, r i j ∧ j ∈ D := by
    by_contra none
    have fixed (j) (walk : Relation.ReflTransGen r a j) : j ∉ D ∧ side j = true := by
      induction walk with
      | refl => exact ⟨ha, sa⟩
      | @tail i j _ e ih =>
        have hj : j ∉ D := fun h => none ⟨i, j, e, h⟩
        exact ⟨hj, (keep i j (sub i j e) ih.1 hj).symm.trans ih.2⟩
    have bad := (fixed b path).2
    simp [sb] at bad
  obtain ⟨_, p, _, hp⟩ := hit (fun _ _ e => e) (reach a b)
  have ap : a ≠ p := fun h => ha (h.symm ▸ hp)
  have bp : b ≠ p := fun h => hb (h.symm ▸ hp)
  obtain ⟨_, q, e, hq⟩ := hit (fun _ _ e => e.1) (survives p a b ap bp)
  exact one_lt_card_iff.mpr ⟨q, p, hq, hp, e.2.2⟩

theorem square_separator_four (symm : Symmetric adj)
    (reach : ∀ i j, Relation.ReflTransGen adj i j) (survives : SurvivesDeletion adj)
    (cut : Separates (Square adj) D side) : 4 ≤ #D :=
  square_separator_double symm (k := 2) (fun _ _ h => separator_two reach survives h) cut

/-- For any nonzero viewing covector, all rival depths compatible with
the incident Gram data agree up to translation and global reflection.
No size bound or affine general position hypothesis is needed. -/
theorem gram_unique_three [Fintype V] {X : V → Fin 3 → ℝ}
    (symm : Symmetric adj) (reach : ∀ i j, Relation.ReflTransGen adj i j)
    (survives : SurvivesDeletion adj) (trans : Transverse (Square adj) X)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) {x y w : V → ℝ}
    (obs : SameReadings adj x y (depth X v) w) : ¬ Nontrivial (depth X v) w := by
  have reachSq (i j) : Relation.ReflTransGen (Square adj) i j :=
    Relation.ReflTransGen.mono (fun _ _ e => Or.inl e) (reach i j)
  have unique := all_views_of_connectivity reachSq trans
    (fun _ _ cut => square_separator_four symm reach survives cut)
  exact unique v hv w (fun i j e => (sq_eq_sq_iff_abs_eq_abs _ _).mp
    (same_iff_square.mp obs i j e))

/-- The hypothesis can hold simultaneously for every eligible graph on
a given finite set of labels, with no lower bound on its cardinality. -/
theorem exists_shared_placement (V : Type*) [Fintype V] :
    ∃ X : V → Fin 3 → ℝ, AffineGeneral X ∧
      ∀ adj : V → V → Prop, Symmetric adj → (∀ i j, Relation.ReflTransGen adj i j) →
        SurvivesDeletion adj → ∀ v, v ≠ 0 → ∀ x y w, SameReadings adj x y (depth X v) w →
          (∃ c : ℝ, ∀ i, w i = depth X v i + c) ∨ (∃ c : ℝ, ∀ i, w i = c - depth X v i) := by
  obtain ⟨X, general, trans⟩ := exists_general_placement V 3
  refine ⟨X, general, ?_⟩
  intro adj symm reach survives v hv x y w obs
  have unique := gram_unique_three symm reach survives (trans (Square adj)) hv obs
  by_contra neither
  exact unique ⟨fun ht => neither (.inl ht), fun hr => neither (.inr hr)⟩

assert_kernel_only TetraStereo.Combinatorics.ProjectedRing.square_separator_double
assert_kernel_only TetraStereo.Combinatorics.ProjectedRing.separator_two
assert_kernel_only TetraStereo.Combinatorics.ProjectedRing.square_separator_four
assert_kernel_only TetraStereo.Combinatorics.ProjectedRing.gram_unique_three
assert_kernel_only TetraStereo.Combinatorics.ProjectedRing.exists_shared_placement

end TetraStereo.Combinatorics.ProjectedRing
