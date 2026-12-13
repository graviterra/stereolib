import TetraStereo.Combinatorics.HandParity

/-! # Products of signs under graph separations

A mark is carried by a specified vertex set. Assigning it to one side
of a separation requires the entire set to lie on that side. An
intersection and a union of assignments are carried by opposite corners
of the two separations. Their orders sum to the original total, so at
least one corner stays within the order bound. This gives the binary
span and product tests without a completeness assumption on the marks.
-/

namespace TetraStereo.Combinatorics.HandSeparations

open Finset HandParity

variable {V I : Type*} [Fintype V] [DecidableEq V]
  {H : V → V → Prop} {K : I → Finset V} {d : ℕ}
  {S T : Finset I} {L R L' R' : Finset V}

/-- An oriented separation carrying an assignment S of the marks.
For undirected graphs H is symmetric. -/
structure Carries (H : V → V → Prop) (K : I → Finset V) (S : Finset I)
    (L R : Finset V) : Prop where
  cover : L ∪ R = univ
  noCross : ∀ i j, i ∈ L \ R → j ∈ R \ L → ¬ H i j
  left : ∀ i ∈ S, K i ⊆ L
  right : ∀ i ∉ S, K i ⊆ R

def family (H : V → V → Prop) (K : I → Finset V) (d : ℕ) : Set (Finset I) :=
  {S | ∃ L R, Carries H K S L R ∧ #(L ∩ R) ≤ d}

private theorem Carries.either (c : Carries H K S L R) (i : V) : i ∈ L ∨ i ∈ R :=
  mem_union.mp (c.cover.symm ▸ mem_univ i)

private theorem Carries.stays (c : Carries H K S L R) {i j : V}
    (edge : H i j) (out : i ∉ R) : j ∈ L := by
  by_contra bad
  exact c.noCross i j (mem_sdiff.mpr ⟨(c.either i).resolve_right out, out⟩)
    (mem_sdiff.mpr ⟨(c.either j).resolve_left bad, bad⟩) edge

variable [DecidableEq I]

/-- The lower corner carries precisely the requested intersection
assignment, even for marks fully contained in a separator. -/
theorem inter_corner (a : Carries H K S L R) (b : Carries H K T L' R') :
    Carries H K (S ∩ T) (L ∩ L') (R ∪ R') where
  cover := by
    apply eq_univ_of_forall
    intro i
    rw [mem_union, mem_inter, mem_union]
    rcases a.either i with h | h
    · rcases b.either i with k | k
      · exact .inl ⟨h, k⟩
      · exact .inr (.inr k)
    · exact .inr (.inl h)
  noCross := by
    intro i j hi hj edge
    have out := (mem_sdiff.mp hi).2
    have l := a.stays edge (fun h => out (mem_union_left _ h))
    have l' := b.stays edge (fun h => out (mem_union_right _ h))
    exact (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨l, l'⟩)
  left := by
    intro i hi
    obtain ⟨s, t⟩ := mem_inter.mp hi
    exact subset_inter (a.left i s) (b.left i t)
  right := by
    intro i hi
    by_cases s : i ∈ S
    · have t : i ∉ T := fun h => hi (mem_inter.mpr ⟨s, h⟩)
      exact (b.right i t).trans subset_union_right
    · exact (a.right i s).trans subset_union_left

/-- The opposite corner carries the union assignment. -/
theorem union_corner (a : Carries H K S L R) (b : Carries H K T L' R') :
    Carries H K (S ∪ T) (L ∪ L') (R ∩ R') where
  cover := by
    apply eq_univ_of_forall
    intro i
    rw [mem_union, mem_union, mem_inter]
    rcases a.either i with h | h
    · exact .inl (.inl h)
    · rcases b.either i with k | k
      · exact .inl (.inr k)
      · exact .inr ⟨h, k⟩
  noCross := by
    intro i j hi hj edge
    have out := (mem_sdiff.mp hi).2
    apply (mem_sdiff.mp hj).2
    by_cases h : i ∈ R
    · have h' : i ∉ R' := fun k => out (mem_inter.mpr ⟨h, k⟩)
      exact mem_union_right _ (b.stays edge h')
    · exact mem_union_left _ (a.stays edge h)
  left := by
    intro i hi
    rcases mem_union.mp hi with s | t
    · exact (a.left i s).trans subset_union_left
    · exact (b.left i t).trans subset_union_right
  right := by
    intro i hi
    exact subset_inter (a.right i (fun h => hi (mem_union_left _ h)))
      (b.right i (fun h => hi (mem_union_right _ h)))

omit [DecidableEq I] in
private theorem order_eq (a : Carries H K S L R) :
    Fintype.card V + #(L ∩ R) = #L + #R := by
  simpa only [a.cover, card_univ] using card_union_add_card_inter L R

/-- The total number of separator vertices, counted with multiplicity,
is unchanged by passing to opposite corners. -/
theorem corner_orders (a : Carries H K S L R) (b : Carries H K T L' R') :
    #((L ∩ L') ∩ (R ∪ R')) + #((L ∪ L') ∩ (R ∩ R')) = #(L ∩ R) + #(L' ∩ R') := by
  have first := order_eq a
  have second := order_eq b
  have lower := order_eq (inter_corner a b)
  have upper := order_eq (union_corner a b)
  have leftCount := card_union_add_card_inter L L'
  have rightCount := card_union_add_card_inter R R'
  omega

theorem family_uncrosses (H : V → V → Prop) (K : I → Finset V) (d : ℕ) :
    Uncrosses (family H K d) := by
  rintro S ⟨L, R, a, small⟩ T ⟨L', R', b, small'⟩
  have total := corner_orders a b
  by_cases fits : #((L ∩ L') ∩ (R ∪ R')) ≤ d
  · exact .inl ⟨_, _, inter_corner a b, fits⟩
  · exact .inr ⟨_, _, union_corner a b, by omega⟩

variable [Fintype I]

omit [DecidableEq I] in
theorem family_whole (H : V → V → Prop) (K : I → Finset V) (d : ℕ) :
    univ ∈ family H K d := by
  refine ⟨univ, ∅, ⟨by simp, ?_, fun i _ => subset_univ _, ?_⟩, by simp⟩
  · intro i j _ hj
    simp at hj
  · intro i hi
    exact (hi (mem_univ i)).elim

/-- The supports generated by order-at-most-d separations are exactly
those constant on every class of marks never separated by the family. -/
theorem graph_span_iff :
    Generated (family H K d) S ↔ ConstantOnClasses (family H K d) S :=
  generated_iff_constant (family_whole H K d) (family_uncrosses H K d)

/-- Repeated marks count once per occurrence in the product. -/
theorem graph_product_iff_even {J : Type*} [Fintype J] (H : V → V → Prop)
    (K : I → Finset V) (d : ℕ) (m : J → I) :
    (∀ S ∈ family H K d, ∀ s : I → ℤ, (∀ i, s i = 1 ∨ s i = -1) →
      (∏ j, if m j ∈ S then -s (m j) else s (m j)) = ∏ j, s (m j)) ↔
      ∀ i, Even #((univ : Finset J).filter fun j => m j ∈ block (family H K d) i) :=
  product_iff_even (family_whole H K d) (family_uncrosses H K d) m

assert_kernel_only TetraStereo.Combinatorics.HandSeparations.inter_corner
assert_kernel_only TetraStereo.Combinatorics.HandSeparations.union_corner
assert_kernel_only TetraStereo.Combinatorics.HandSeparations.corner_orders
assert_kernel_only TetraStereo.Combinatorics.HandSeparations.family_uncrosses
assert_kernel_only TetraStereo.Combinatorics.HandSeparations.family_whole
assert_kernel_only TetraStereo.Combinatorics.HandSeparations.graph_span_iff
assert_kernel_only TetraStereo.Combinatorics.HandSeparations.graph_product_iff_even

end TetraStereo.Combinatorics.HandSeparations
