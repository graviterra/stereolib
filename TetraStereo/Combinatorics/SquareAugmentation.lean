import TetraStereo.Combinatorics.ProjectedPairs

/-! # Testing augmentations of a graph square

For a connected undirected graph G, consider any graph H containing
its square. A separator of H with at most three vertices must have a
shore whose entire G-boundary consists of one vertex x. Thus only
unions of components after deleting x need a neighbour-count test.
The test includes the case when fewer than four vertices lie outside
the union.
-/

namespace TetraStereo.Combinatorics.SquareAugmentation

open Finset ProjectedTurns TwoColourSeparation ProjectedConnectivity ProjectedPairs

noncomputable section

variable {V : Type*} {G H : V → V → Prop} {D A : Finset V} {side : V → Bool} {x : V}

/-- A nonempty union of components after deleting x. -/
def UnionAway (G : V → V → Prop) (x : V) (A : Finset V) : Prop :=
  A.Nonempty ∧ x ∉ A ∧ ∀ i j, i ∈ A → G i j → j ≠ x → j ∈ A

/-- Equivalently, membership persists along any path avoiding x. -/
theorem union_away_iff_paths :
    UnionAway G x A ↔ A.Nonempty ∧ x ∉ A ∧ ∀ i j, i ∈ A →
      Relation.ReflTransGen (fun u v => G u v ∧ u ≠ x ∧ v ≠ x) i j → j ∈ A := by
  constructor
  · rintro ⟨ne, hx, closed⟩
    refine ⟨ne, hx, ?_⟩
    intro i j hi path
    induction path with
    | refl => exact hi
    | tail _ e ih => exact closed _ _ ih e.1 e.2.2
  · rintro ⟨ne, hx, paths⟩
    refine ⟨ne, hx, ?_⟩
    intro i j hi e hj
    have ix : i ≠ x := fun h => hx (h ▸ hi)
    exact paths i j hi (.single ⟨e, ix, hj⟩)

variable [Fintype V]

/-- External neighbours count each vertex once, even when several edges
reach it. Either orientation of a recorded pair suffices. -/
def external (H : V → V → Prop) (A : Finset V) : Finset V := by
  classical
  exact univ.filter (fun v => v ∉ A ∧ ∃ u ∈ A, H u v ∨ H v u)

theorem mem_external {v : V} :
    v ∈ external H A ↔ v ∉ A ∧ ∃ u ∈ A, H u v ∨ H v u := by
  classical
  simp [external]

def shore (D : Finset V) (side : V → Bool) (bit : Bool) : Finset V := by
  classical
  exact univ.filter (fun i => i ∉ D ∧ side i = bit)

theorem mem_shore {i : V} {bit : Bool} :
    i ∈ shore D side bit ↔ i ∉ D ∧ side i = bit := by
  classical
  simp [shore]

private theorem shore_nonempty (cut : Separates H D side) (bit : Bool) :
    (shore D side bit).Nonempty := by
  cases bit
  · obtain ⟨i, hi⟩ := cut.2.1
    exact ⟨i, mem_shore.mpr hi⟩
  · obtain ⟨i, hi⟩ := cut.1
    exact ⟨i, mem_shore.mpr hi⟩

private theorem external_subset (cut : Separates H D side) (bit : Bool) :
    external H (shore D side bit) ⊆ D := by
  intro p hp
  obtain ⟨out, i, hi, edge⟩ := mem_external.mp hp
  obtain ⟨id', si⟩ := mem_shore.mp hi
  by_contra pd
  have eq : side p = side i :=
    edge.elim (fun e => (cut.2.2 i p e id' pd).symm) (fun e => cut.2.2 p i e pd id')
  exact out (mem_shore.mpr ⟨pd, eq.trans si⟩)

/-- The two G-boundaries of an H-cut are nonempty disjoint subsets of
the separator. A common neighbour would join the shores in the square. -/
theorem square_boundaries (symm : Symmetric G)
    (reach : ∀ i j, Relation.ReflTransGen G i j)
    (aug : ∀ i j, Square G i j → H i j) (cut : Separates H D side) :
    (∀ bit, (external G (shore D side bit)).Nonempty ∧ external G (shore D side bit) ⊆ D) ∧
    Disjoint (external G (shore D side true)) (external G (shore D side false)) := by
  have base : Separates G D side :=
    ⟨cut.1, cut.2.1, fun i j e => cut.2.2 i j (aug i j (.inl e))⟩
  constructor
  · intro bit
    refine ⟨?_, external_subset base bit⟩
    obtain ⟨a, ha⟩ := shore_nonempty cut bit
    obtain ⟨b, hb⟩ := shore_nonempty cut (!bit)
    by_contra empty
    have all (j) : j ∈ shore D side bit := by
      induction reach a j with
      | refl => exact ha
      | @tail i j _ e ih =>
        by_contra outside
        exact empty ⟨j, mem_external.mpr ⟨outside, i, ih, .inl e⟩⟩
    have eq := (mem_shore.mp (all b)).2.symm.trans (mem_shore.mp hb).2
    cases bit <;> contradiction
  · apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨_, i, hi, pi⟩ := mem_external.mp hp
    obtain ⟨_, j, hj, pj⟩ := mem_external.mp hq
    obtain ⟨id', si⟩ := mem_shore.mp hi
    obtain ⟨jd, sj⟩ := mem_shore.mp hj
    have link : Square G i j := .inr ⟨p, pi.elim (fun e => symm e) id, pj.elim (fun e => symm e) id⟩
    have eq := cut.2.2 i j (aug i j link) id' jd
    simp [si, sj] at eq

/-- Every small cut has a shore with exactly one external G-neighbour. -/
theorem singleton_boundary (symm : Symmetric G)
    (reach : ∀ i j, Relation.ReflTransGen G i j)
    (aug : ∀ i j, Square G i j → H i j) (cut : Separates H D side) (small : #D ≤ 3) :
    ∃ bit x, x ∈ D ∧ external G (shore D side bit) = {x} := by
  classical
  obtain ⟨both, disj⟩ := square_boundaries symm reach aug cut
  have left := (both true).1.card_pos
  have right := (both false).1.card_pos
  have bound := card_le_card (union_subset (both true).2 (both false).2)
  rw [card_union_of_disjoint disj] at bound
  obtain ⟨bit, one⟩ : ∃ bit, #(external G (shore D side bit)) = 1 := by
    by_cases h : #(external G (shore D side true)) = 1
    · exact ⟨true, h⟩
    · exact ⟨false, by omega⟩
  obtain ⟨x, eq⟩ := card_eq_one.mp one
  exact ⟨bit, x, (both bit).2 (by rw [eq]; exact mem_singleton_self _), eq⟩

theorem cut_union_away (symm : Symmetric G)
    (reach : ∀ i j, Relation.ReflTransGen G i j)
    (aug : ∀ i j, Square G i j → H i j) (cut : Separates H D side) (small : #D ≤ 3) :
    ∃ bit x, x ∈ D ∧ UnionAway G x (shore D side bit) := by
  obtain ⟨bit, x, xd, eq⟩ := singleton_boundary symm reach aug cut small
  refine ⟨bit, x, xd, shore_nonempty cut bit, fun h => (mem_shore.mp h).1 xd, ?_⟩
  intro i j hi e ne
  by_contra out
  have mem : j ∈ external G (shore D side bit) := mem_external.mpr ⟨out, i, hi, .inl e⟩
  rw [eq] at mem
  exact ne (mem_singleton.mp mem)

/-- At least four external neighbours are required unless the entire
complement is already adjacent to A. -/
def Saturated (H : V → V → Prop) (A : Finset V) : Prop :=
  min 4 (Fintype.card V - #A) ≤ #(external H A)

theorem saturated_iff_cover :
    Saturated H A ↔ 4 ≤ #(external H A) ∨ ∀ i, i ∉ A → i ∈ external H A := by
  classical
  have sub : external H A ⊆ univ \ A :=
    fun i hi => mem_sdiff.mpr ⟨mem_univ i, (mem_external.mp hi).1⟩
  unfold Saturated
  rw [min_le_iff, ← card_univ_diff A]
  apply or_congr_right
  constructor
  · intro bound i hi
    rw [eq_of_subset_of_card_le sub bound]
    exact mem_sdiff.mpr ⟨mem_univ i, hi⟩
  · intro cover
    exact card_le_card (fun i hi => cover i (mem_sdiff.mp hi).2)

/-- Failing the count makes the external neighbours themselves a small
separator. Conversely a surviving opposite shore leaves a vertex outside
the boundary, so saturation forces at least four deletions. -/
theorem saturated_iff_shore (ne : A.Nonempty) :
    Saturated H A ↔ ∀ D side bit, Separates H D side → shore D side bit = A → 3 < #D := by
  classical
  rw [saturated_iff_cover]
  constructor
  · rintro (many | cover) D side bit cut rfl
    · exact many.trans (card_le_card (external_subset cut bit))
    · obtain ⟨b, hb⟩ := shore_nonempty cut (!bit)
      have out : b ∉ shore D side bit := by
        intro inside
        have eq := (mem_shore.mp inside).2.symm.trans (mem_shore.mp hb).2
        cases bit <;> contradiction
      exact ((mem_shore.mp hb).1 (external_subset cut bit (cover b out))).elim
  · intro lower
    by_cases cover : ∀ i, i ∉ A → i ∈ external H A
    · exact Or.inr cover
    left
    push Not at cover
    obtain ⟨b, ba, bd⟩ := cover
    obtain ⟨a, ha⟩ := ne
    let s := fun i => decide (i ∈ A)
    have cut : Separates H (external H A) s := by
      refine ⟨⟨a, fun h => (mem_external.mp h).1 ha, decide_eq_true ha⟩,
        ⟨b, bd, decide_eq_false ba⟩, ?_⟩
      intro i j e hi hj
      apply decide_eq_decide.mpr
      constructor
      · intro ia
        by_contra ja
        exact hj (mem_external.mpr ⟨ja, i, ia, .inl e⟩)
      · intro ja
        by_contra ia
        exact hi (mem_external.mpr ⟨ia, j, ja, .inr e⟩)
    apply lower _ _ true cut
    ext i
    rw [mem_shore]
    simp only [s, decide_eq_true_eq]
    exact ⟨And.right, fun hi => ⟨fun h => (mem_external.mp h).1 hi, hi⟩⟩

/-- Exact augmentation test. It suffices to check unions of components
of G after deleting one vertex, even when H has many more edges. -/
theorem square_augmentation_iff (symm : Symmetric G)
    (reach : ∀ i j, Relation.ReflTransGen G i j)
    (aug : ∀ i j, Square G i j → H i j) :
    (∀ D side, Separates H D side → 3 < #D) ↔
      ∀ x A, UnionAway G x A → Saturated H A := by
  constructor
  · intro lower x A part
    exact (saturated_iff_shore part.1).mpr (fun D side _ cut _ => lower D side cut)
  · intro test D side cut
    by_contra! small
    obtain ⟨bit, x, _, part⟩ := cut_union_away symm reach aug cut small
    exact Nat.not_lt_of_le small
      ((saturated_iff_shore part.1).mp (test x _ part) D side bit cut rfl)

/-- A forbidden cut can always be chosen with one singleton boundary
in G. In fact the original separator and shore assignment suffice. -/
theorem no_small_cut_iff (symm : Symmetric G)
    (reach : ∀ i j, Relation.ReflTransGen G i j)
    (aug : ∀ i j, Square G i j → H i j) :
    (∀ D side, Separates H D side → 3 < #D) ↔
      ¬ ∃ D side, Separates H D side ∧ #D ≤ 3 ∧
        ∃ bit x, x ∈ D ∧ external G (shore D side bit) = {x} := by
  constructor
  · rintro lower ⟨D, side, cut, small, _⟩
    exact Nat.not_lt_of_le small (lower D side cut)
  · intro none D side cut
    by_contra! small
    exact none ⟨D, side, cut, small, singleton_boundary symm reach aug cut small⟩

/-- In dimension three, the same neighbour counts test separation of
all pairs of compatible lifts in every view. -/
theorem all_pairs_iff_saturated {X : V → Fin 3 → ℝ} (symm : Symmetric G)
    (reach : ∀ i j, Relation.ReflTransGen G i j) (aug : ∀ i j, Square G i j → H i j)
    (large : 5 ≤ Fintype.card V) (general : AffineGeneral X)
    (trans : PairTransverse (Square G) H X) :
    AllPairs (Square G) H X ↔ ∀ x A, UnionAway G x A → Saturated H A := by
  have reachSq (i j) : Relation.ReflTransGen (Square G) i j :=
    Relation.ReflTransGen.mono (fun _ _ e => Or.inl e) (reach i j)
  exact (all_pairs_iff_connectivity reachSq aug large general trans).trans
    (square_augmentation_iff symm reach aug)

assert_kernel_only TetraStereo.Combinatorics.SquareAugmentation.union_away_iff_paths
assert_kernel_only TetraStereo.Combinatorics.SquareAugmentation.mem_external
assert_kernel_only TetraStereo.Combinatorics.SquareAugmentation.mem_shore
assert_kernel_only TetraStereo.Combinatorics.SquareAugmentation.square_boundaries
assert_kernel_only TetraStereo.Combinatorics.SquareAugmentation.singleton_boundary
assert_kernel_only TetraStereo.Combinatorics.SquareAugmentation.cut_union_away
assert_kernel_only TetraStereo.Combinatorics.SquareAugmentation.saturated_iff_cover
assert_kernel_only TetraStereo.Combinatorics.SquareAugmentation.saturated_iff_shore
assert_kernel_only TetraStereo.Combinatorics.SquareAugmentation.square_augmentation_iff
assert_kernel_only TetraStereo.Combinatorics.SquareAugmentation.no_small_cut_iff
assert_kernel_only TetraStereo.Combinatorics.SquareAugmentation.all_pairs_iff_saturated

end

end TetraStereo.Combinatorics.SquareAugmentation
