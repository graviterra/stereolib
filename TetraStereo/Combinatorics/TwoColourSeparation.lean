import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import TetraStereo.KernelOnly

/-! # Separating a graph by two systems of component labels

Think of a vertex as a pair of labels, one red and one blue. Adjacent
vertices must share at least one label. Both coordinates vary. Start
with two pairs that disagree in both coordinates on opposite shores.
Grow a set of retained vertices, adding a pair with one new label to
the shore of its old label. A maximal such set covers all labels by
connectivity. It contains at least r + b − 2 vertices, where r and b
are the counts of labels, and no label occurs on both shores.

Conversely a vertex separator gives two systems of labels attaining
the corresponding count. Quotients by the coloured edge relations
then give the exact threshold for actual component counts. The arithmetic
uses addition to avoid truncated subtraction of natural numbers.
-/

namespace TetraStereo.Combinatorics.TwoColourSeparation

open Finset

variable {V R B : Type*} {adj : V → V → Prop} {red : V → R} {blue : V → B}

/-- Both shores have a surviving vertex. Edges between survivors stay
on one shore. No condition is imposed on the side assigned to a deletion. -/
def Separates (adj : V → V → Prop) (deleted : Finset V) (side : V → Bool) : Prop :=
  (∃ i, i ∉ deleted ∧ side i = true) ∧ (∃ j, j ∉ deleted ∧ side j = false) ∧
    ∀ i j, adj i j → i ∉ deleted → j ∉ deleted → side i = side j

def Shares (red : V → R) (blue : V → B) (i j : V) : Prop :=
  red i = red j ∨ blue i = blue j

private def Consistent (f : V → R) (U : Finset V) (side : V → Bool) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, f i = f j → side i = side j

section Growth

variable [DecidableEq V] [DecidableEq R] [DecidableEq B] {a b : V} {U : Finset V}

private def Good (red : V → R) (blue : V → B) (a b : V) (U : Finset V) : Prop :=
  a ∈ U ∧ b ∈ U ∧ #(U.image red) + #(U.image blue) ≤ #U + 2 ∧
    ∃ side, side a = true ∧ side b = false ∧ Consistent red U side ∧ Consistent blue U side

omit [DecidableEq V] in
private theorem swap (g : Good red blue a b U) : Good blue red a b U := by
  obtain ⟨ha, hb, count, side, sa, sb, r, t⟩ := g
  exact ⟨ha, hb, by omega, side, sa, sb, t, r⟩

omit [DecidableEq R] in
private theorem pair {f : V → R} {side : V → Bool} (diff : f a ≠ f b) :
    Consistent f {a, b} side := by
  intro i hi j hj h
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rfl
  · exact (diff h).elim
  · exact (diff h.symm).elim
  · rfl

private theorem seed (hr : red a ≠ red b) (hb : blue a ≠ blue b) :
    Good red blue a b {a, b} := by
  have ne : a ≠ b := fun h => hr (congrArg red h)
  let side := fun i => decide (i = a)
  refine ⟨by simp, by simp, ?_, side, by simp [side], by simp [side, ne.symm],
    pair hr, pair hb⟩
  have h : #({a, b} : Finset V) = 2 := by simp [ne]
  exact (Nat.add_le_add card_image_le card_image_le).trans (by omega)

omit [DecidableEq R] in
private theorem extend {f : V → R} {side : V → Bool} {x : V} {bit : Bool}
    (old : Consistent f U side) (fresh : x ∉ U)
    (ok : ∀ i ∈ U, f x = f i → bit = side i) :
    Consistent f (insert x U) (fun i => if i = x then bit else side i) := by
  have ne (i) (hi : i ∈ U) : i ≠ x := fun h => fresh (h ▸ hi)
  intro i oldi j oldj eq
  rcases mem_insert.mp oldi with rfl | hi <;> rcases mem_insert.mp oldj with rfl | hj
  · rfl
  · simpa only [if_pos rfl, if_neg (ne j hj)] using ok j hj eq
  · simpa only [if_pos rfl, if_neg (ne i hi)] using (ok i hi eq.symm).symm
  · simpa only [if_neg (ne i hi), if_neg (ne j hj)] using old i hi j hj eq

/-- One label already occurs, fixing the shore. The other one is new. -/
private theorem grow (g : Good red blue a b U) {x : V}
    (hr : red x ∈ U.image red) (hb : blue x ∉ U.image blue) :
    Good red blue a b (insert x U) := by
  obtain ⟨ha, hd, count, side, sa, sd, r, t⟩ := g
  have fresh : x ∉ U := fun hx => hb (mem_image_of_mem blue hx)
  have na : a ≠ x := fun h => fresh (h ▸ ha)
  have nb : b ≠ x := fun h => fresh (h ▸ hd)
  obtain ⟨y, hy, eq⟩ := mem_image.mp hr
  refine ⟨mem_insert_of_mem ha, mem_insert_of_mem hd, ?_,
    fun i => if i = x then side y else side i, by simp [na, sa], by simp [nb, sd],
    extend r fresh ?_, extend t fresh ?_⟩
  · rw [image_insert, image_insert, card_insert_of_mem hr, card_insert_of_notMem hb,
      card_insert_of_notMem fresh]
    omega
  · exact fun i hi e => r y hy i hi (eq.trans e)
  · exact fun i hi e => (hb (mem_image.mpr ⟨i, hi, e.symm⟩)).elim

private theorem covers (g : Good red blue a b U)
    (maximal : ∀ W, Good red blue a b W → #W ≤ #U)
    (reach : ∀ j, Relation.ReflTransGen adj a j)
    (share : ∀ i j, adj i j → Shares red blue i j) (j : V) :
    red j ∈ U.image red ∧ blue j ∈ U.image blue := by
  have both (i) : red i ∈ U.image red ↔ blue i ∈ U.image blue := by
    constructor
    · intro r
      by_contra t
      have bad := maximal _ (grow g r t)
      rw [card_insert_of_notMem (show i ∉ U from fun h => t (mem_image_of_mem blue h))] at bad
      omega
    · intro t
      by_contra r
      have bad := maximal _ (swap (grow (swap g) t r))
      rw [card_insert_of_notMem (show i ∉ U from fun h => r (mem_image_of_mem red h))] at bad
      omega
  induction reach j with
  | refl => exact ⟨mem_image_of_mem red g.1, mem_image_of_mem blue g.1⟩
  | @tail i j _ e ih =>
    rcases share i j e with eq | eq
    · have h : red j ∈ U.image red := eq ▸ ih.1
      exact ⟨h, (both j).mp h⟩
    · have h : blue j ∈ U.image blue := eq ▸ ih.2
      exact ⟨(both j).mpr h, h⟩

variable [Fintype V]

omit [DecidableEq V] in
private theorem distinct_pair (hr : 1 < #(univ.image red)) (hb : 1 < #(univ.image blue)) :
    ∃ i j, red i ≠ red j ∧ blue i ≠ blue j := by
  obtain ⟨_, _, u, v, r⟩ := one_lt_card_iff.mp hr
  obtain ⟨a, _, rfl⟩ := mem_image.mp u
  obtain ⟨b, _, rfl⟩ := mem_image.mp v
  by_cases t : blue a = blue b
  · obtain ⟨_, _, s, q, ne⟩ := one_lt_card_iff.mp hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp s
    obtain ⟨j, _, rfl⟩ := mem_image.mp q
    obtain ⟨x, hx⟩ : ∃ x, blue a ≠ blue x := by
      by_cases h : blue a = blue i
      · exact ⟨j, h.symm ▸ ne⟩
      · exact ⟨i, h⟩
    by_cases h : red a = red x
    · exact ⟨b, x, fun e => r (h.trans e.symm), fun e => hx (t.trans e)⟩
    · exact ⟨a, x, h, hx⟩
  · exact ⟨a, b, r, t⟩

omit [DecidableEq V] in
private theorem full (f : V → R) (seen : ∀ i, f i ∈ U.image f) :
    univ.image f = U.image f := by
  apply Subset.antisymm
  · intro t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact seen i
  · exact image_mono f (subset_univ U)

/-- The separator works even for the graph of all pairs sharing a label.
The original graph need only supply paths between vertices. -/
theorem separator_of_labels
    (reach : ∀ i j, Relation.ReflTransGen adj i j)
    (share : ∀ i j, adj i j → Shares red blue i j)
    (hr : 1 < #(univ.image red)) (hb : 1 < #(univ.image blue)) :
    ∃ D side, Separates (Shares red blue) D side ∧
      #D + #(univ.image red) + #(univ.image blue) ≤ Fintype.card V + 2 := by
  classical
  obtain ⟨a, b, ra, ba⟩ := distinct_pair hr hb
  let sets := (univ : Finset V).powerset.filter (Good red blue a b)
  have eligible (U) : U ∈ sets ↔ Good red blue a b U := by simp [sets]
  have existsSet : sets.Nonempty := ⟨_, (eligible _).mpr (seed ra ba)⟩
  obtain ⟨U, hu, best⟩ := exists_max_image sets Finset.card existsSet
  have g := (eligible U).mp hu
  have all := covers g (fun W h => best W ((eligible W).mpr h)) (reach a) share
  obtain ⟨ha, hb', count, side, sa, sb, r, t⟩ := g
  refine ⟨univ \ U, side, ⟨⟨a, by simp [ha], sa⟩, ⟨b, by simp [hb'], sb⟩, ?_⟩, ?_⟩
  · intro i j e hi hj
    simp at hi hj
    exact e.elim (r i hi j hj) (t i hi j hj)
  · rw [full (U := U) red (fun i => (all i).1), full (U := U) blue (fun i => (all i).2)]
    have size := card_sdiff_add_card_eq_card (subset_univ U)
    rw [card_univ] at size
    omega

end Growth

variable [Fintype V]

private theorem all_labels [Fintype R] [DecidableEq R] (onto : Function.Surjective red) :
    #(univ.image red) = Fintype.card R := by
  have eq : univ.image red = univ := by
    ext x
    obtain ⟨i, rfl⟩ := onto x
    exact iff_of_true (mem_image_of_mem red (mem_univ i)) (mem_univ _)
  rw [eq, card_univ]

/-- The bound in terms of the sizes of two surjective labellings. -/
theorem separator_of_surjections [Fintype R] [Fintype B]
    (reach : ∀ i j, Relation.ReflTransGen adj i j)
    (share : ∀ i j, adj i j → Shares red blue i j)
    (ontoR : Function.Surjective red) (ontoB : Function.Surjective blue)
    (hr : 1 < Fintype.card R) (hb : 1 < Fintype.card B) :
    ∃ D side, Separates adj D side ∧
      #D + Fintype.card R + Fintype.card B ≤ Fintype.card V + 2 := by
  classical
  rw [← all_labels ontoR] at hr ⊢
  rw [← all_labels ontoB] at hb ⊢
  obtain ⟨D, side, ⟨a, b, keep⟩, size⟩ := separator_of_labels reach share hr hb
  exact ⟨D, side, ⟨a, b, fun i j e => keep i j (share i j e)⟩, size⟩

section Converse

variable [DecidableEq V]

private def label (A : Finset V) (b i : V) : V := if i ∈ A then i else b

private theorem label_count {A : Finset V} {b : V} (hb : b ∉ A) :
    #(univ.image (label A b)) = #A + 1 := by
  have eq : univ.image (label A b) = insert b A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      by_cases hi : i ∈ A <;> simp [label, hi]
    · intro hx
      rcases mem_insert.mp hx with rfl | h
      · exact mem_image.mpr ⟨x, mem_univ x, by simp [label, hb]⟩
      · exact mem_image.mpr ⟨x, mem_univ x, by simp [label, h]⟩
  rw [eq, card_insert_of_notMem hb]

/-- Give each survivor its own label of its shore's colour. Use a single
common label of that colour everywhere else, including the separator. -/
theorem labels_of_separator {D : Finset V} {side : V → Bool} (cut : Separates adj D side) :
    ∃ r b : V → V, (∀ i j, adj i j → Shares r b i j) ∧
      1 < #(univ.image r) ∧ 1 < #(univ.image b) ∧
      #D + #(univ.image r) + #(univ.image b) = Fintype.card V + 2 := by
  obtain ⟨⟨a, ha, sa⟩, ⟨b, hb, sb⟩, keep⟩ := cut
  let U := univ \ D
  let A := U.filter (fun i => side i = true)
  let B := U.filter (fun i => ¬ side i = true)
  have aa : a ∈ A := by simp [A, U, ha, sa]
  have bb : b ∈ B := by simp [B, U, hb, sb]
  have ab : a ∉ B := by simp [B, sa]
  have ba : b ∉ A := by simp [A, sb]
  have notB (i) (hi : i ∈ A) : i ∉ B := by
    exact fun h => (mem_filter.mp h).2 (mem_filter.mp hi).2
  refine ⟨label A b, label B a, ?_, ?_⟩
  · intro i j e
    have noCross (u v) (hu : u ∈ A) (ev : adj u v ∨ adj v u) : v ∉ B := by
      intro hv
      obtain ⟨uU, su⟩ := mem_filter.mp hu
      obtain ⟨vU, sv⟩ := mem_filter.mp hv
      have ud := (mem_sdiff.mp uU).2
      have vd := (mem_sdiff.mp vU).2
      have eq : side u = side v :=
        ev.elim (fun h => keep u v h ud vd) (fun h => (keep v u h vd ud).symm)
      exact sv (eq.symm.trans su)
    by_cases hi : i ∈ A
    · right
      simp [label, notB i hi, noCross i j hi (.inl e)]
    by_cases hj : j ∈ A
    · right
      simp [label, notB j hj, noCross j i hj (.inr e)]
    left
    simp [label, hi, hj]
  · rw [label_count ba, label_count ab]
    have posA := card_pos.mpr (show A.Nonempty from ⟨a, aa⟩)
    have posB := card_pos.mpr (show B.Nonempty from ⟨b, bb⟩)
    have sides : #A + #B = #U := card_filter_add_card_filter_not (s := U) (fun i => side i = true)
    have size : #U + #D = Fintype.card V := card_sdiff_add_card_eq_card (subset_univ D)
    omega

end Converse

/-- Connected components, including isolated vertices. The quotient
identifies the endpoints of every edge and takes equivalence closure. -/
noncomputable def components (edges : V → V → Prop) : ℕ := by
  classical
  exact #(univ.image (Quot.mk edges))

def Edges (adj : V → V → Prop) (colour : V → V → Bool) (bit : Bool) (i j : V) : Prop :=
  adj i j ∧ colour i j = bit

private theorem components_ge [DecidableEq V] {edges : V → V → Prop} (f : V → V)
    (constant : ∀ i j, edges i j → f i = f j) : #(univ.image f) ≤ components edges := by
  classical
  let g : Quot edges → V := Quot.lift f (fun {_ _} e => constant _ _ e)
  have eq : univ.image f = (univ.image (Quot.mk edges)).image g := by
    rw [image_image]
    rfl
  rw [eq]
  exact card_image_le

/-- From actual component counts to a separator. -/
theorem separator_of_colours (reach : ∀ i j, Relation.ReflTransGen adj i j)
    {colour : V → V → Bool} (hr : 1 < components (Edges adj colour true))
    (hb : 1 < components (Edges adj colour false)) :
    ∃ D side, Separates adj D side ∧
      #D + components (Edges adj colour true) + components (Edges adj colour false) ≤
        Fintype.card V + 2 := by
  classical
  have share (i j) (e : adj i j) :
      Shares (Quot.mk (Edges adj colour true)) (Quot.mk (Edges adj colour false)) i j := by
    cases h : colour i j
    · exact Or.inr (Quot.sound ⟨e, h⟩)
    · exact Or.inl (Quot.sound ⟨e, h⟩)
  obtain ⟨D, side, ⟨a, b, keep⟩, size⟩ := separator_of_labels reach share hr hb
  exact ⟨D, side, ⟨a, b, fun i j e => keep i j (share i j e)⟩, size⟩

/-- A separator yields a symmetric edge colouring with enough components.
Every red edge joins vertices with equal red labels. All remaining edges
are blue and hence join vertices with equal blue labels. -/
theorem colours_of_separator {D : Finset V} {side : V → Bool} (cut : Separates adj D side) :
    ∃ colour : V → V → Bool, (∀ i j, colour i j = colour j i) ∧
      1 < components (Edges adj colour true) ∧ 1 < components (Edges adj colour false) ∧
      Fintype.card V + 2 ≤
        #D + components (Edges adj colour true) + components (Edges adj colour false) := by
  classical
  obtain ⟨r, b, share, hr, hb, count⟩ := labels_of_separator cut
  let colour := fun i j => decide (r i = r j)
  have redCount : #(univ.image r) ≤ components (Edges adj colour true) := by
    apply components_ge
    intro i j e
    exact of_decide_eq_true e.2
  have blueCount : #(univ.image b) ≤ components (Edges adj colour false) := by
    apply components_ge
    intro i j e
    exact (share i j e.1).resolve_left (of_decide_eq_false e.2)
  refine ⟨colour, ?_, hr.trans_le redCount, hb.trans_le blueCount, by omega⟩
  intro i j
  simp [colour, eq_comm]

/-- A connected finite graph has a separator of size at most k precisely
when its edges admit two disconnected colours with at least n + 2 − k
components in total. Isolated vertices count in both spanning subgraphs. -/
theorem separator_iff_colours (reach : ∀ i j, Relation.ReflTransGen adj i j) (k : ℕ) :
    (∃ D side, Separates adj D side ∧ #D ≤ k) ↔
      ∃ colour : V → V → Bool, (∀ i j, colour i j = colour j i) ∧
        1 < components (Edges adj colour true) ∧ 1 < components (Edges adj colour false) ∧
        Fintype.card V + 2 ≤
          k + components (Edges adj colour true) + components (Edges adj colour false) := by
  constructor
  · rintro ⟨D, side, cut, small⟩
    obtain ⟨colour, symm, r, b, large⟩ := colours_of_separator cut
    exact ⟨colour, symm, r, b, by omega⟩
  · rintro ⟨colour, _, r, b, large⟩
    obtain ⟨D, side, cut, size⟩ := separator_of_colours reach r b
    exact ⟨D, side, cut, by omega⟩

/-- When n ≥ d + 2 the left side expresses (d + 1)-vertex-connectivity.
The right side puts the lower bound d on n + 1 − r − b for every eligible
colouring. This formulation also covers complete graphs. -/
theorem connectivity_threshold (reach : ∀ i j, Relation.ReflTransGen adj i j) (d : ℕ) :
    (∀ D side, Separates adj D side → d < #D) ↔
      ∀ colour : V → V → Bool, (∀ i j, colour i j = colour j i) →
        1 < components (Edges adj colour true) → 1 < components (Edges adj colour false) →
          d + components (Edges adj colour true) + components (Edges adj colour false) ≤
            Fintype.card V + 1 := by
  constructor
  · intro lower colour _ r b
    obtain ⟨D, side, cut, size⟩ := separator_of_colours reach r b
    have := lower D side cut
    omega
  · intro bound D side cut
    obtain ⟨colour, symm, r, b, large⟩ := colours_of_separator cut
    have := bound colour symm r b
    omega

/-- For any minimum separator there is a colouring attaining equality. -/
theorem sharp_at_minimum (reach : ∀ i j, Relation.ReflTransGen adj i j)
    {D : Finset V} {side : V → Bool} (cut : Separates adj D side)
    (minimum : ∀ D' side', Separates adj D' side' → #D ≤ #D') :
    ∃ colour : V → V → Bool, (∀ i j, colour i j = colour j i) ∧
      1 < components (Edges adj colour true) ∧ 1 < components (Edges adj colour false) ∧
      #D + components (Edges adj colour true) + components (Edges adj colour false) =
        Fintype.card V + 2 := by
  obtain ⟨colour, symm, r, b, large⟩ := colours_of_separator cut
  obtain ⟨D', side', other, size⟩ := separator_of_colours reach r b
  have := minimum D' side' other
  exact ⟨colour, symm, r, b, by omega⟩

assert_kernel_only TetraStereo.Combinatorics.TwoColourSeparation.separator_of_labels
assert_kernel_only TetraStereo.Combinatorics.TwoColourSeparation.separator_of_surjections
assert_kernel_only TetraStereo.Combinatorics.TwoColourSeparation.labels_of_separator
assert_kernel_only TetraStereo.Combinatorics.TwoColourSeparation.separator_of_colours
assert_kernel_only TetraStereo.Combinatorics.TwoColourSeparation.colours_of_separator
assert_kernel_only TetraStereo.Combinatorics.TwoColourSeparation.separator_iff_colours
assert_kernel_only TetraStereo.Combinatorics.TwoColourSeparation.connectivity_threshold
assert_kernel_only TetraStereo.Combinatorics.TwoColourSeparation.sharp_at_minimum

end TetraStereo.Combinatorics.TwoColourSeparation
