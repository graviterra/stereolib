import Mathlib.Data.Finset.Max
import TetraStereo.Certificate.CanonicalSphereKey
import TetraStereo.KernelOnly

/-! # The marked spine of the single-ring polyene family

Trees list atomic numbers (C = 6, H = 1); an entered carbon duplicate is a
carbon with no children. The first child of each distinguished parent follows
the marked path. This is an address before any sorting, not an order of
priority. Radius zero retains the root; the root of an arm lies in sphere one.
-/

namespace TetraStereo.Combinatorics.MarkedPolyenePrefix

open TetraStereo.Certificate.CanonicalSphereKey

abbrev Tree := HTree Nat

private def hyd : Tree := .node 1 []
private def dup : Tree := .node 6 []

/-- An incoming single bond reaches a methylene carbon. -/
def meth (x : Tree) : Tree := .node 6 [x, hyd, hyd]

/-- The next CH is the proximal member of a backward double bond. -/
def proximal (p : Tree) : Tree := .node 6 [p, dup, hyd]

/-- Four carbons before the next marked continuation. The distal carbon has a
back-edge duplicate of its CH partner, a marked continuation and a side arm. -/
def four (next side : Tree) : Tree := meth (meth (proximal (.node 6 [next, side, dup])))

/-- Two methylenes followed by the carbon on which the final comparison acts. -/
def tip (children : List Tree) : Tree := meth (meth (.node 6 children))

/-- The three possible outward blocks at that carbon. -/
def entered : List Tree := []
def methyl : List Tree := [hyd, hyd, hyd]
def fresh : List Tree := [dup, dup, hyd]

/-- F₁ = CCC=C, Fₖ₊₁ = CCC=C(Fₖ)Fₖ, indexed from zero.
The far end of F₁ is CH₂ with a back-edge duplicate. -/
def full : Nat → Tree
  | 0 => meth (meth (proximal (.node 6 [dup, hyd, hyd])))
  | n+1 => four (full n) (full n)

/-- A marked spine, with one side continuation at each four-carbon fork. -/
def spine (side : Nat → Tree) (base : Tree) : Nat → Tree
  | 0 => base
  | n+1 => four (spine side base n) (side n)

/-- M₁ = CCC; each further fork advances its unique marked continuation. -/
def pendant (n : Nat) := spine full (tip methyl) n

/-- Retain all labels through the given radius, with multiplicities. -/
def cut : Nat → Tree → Tree
  | 0, .node z _ => .node z []
  | d+1, .node z cs => .node z (cs.map (cut d))

private theorem cut_four (d : Nat) (x y : Tree) :
    cut (d+4) (four x y) = four (cut d x) (cut d y) := by
  cases d <;> rfl

/-- A complete fork of greater depth has exactly the shorter full fragment's
atomic-number prefix through its last displayed carbon. -/
theorem full_prefix (n j : Nat) :
    cut (4*n+3) (full (n+j)) = cut (4*n+3) (full n) := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    rw [show 4*(n+1)+3 = (4*n+3)+4 by omega, show n+1+j=(n+j)+1 by omega]
    change cut ((4*n+3)+4) (four (full (n+j)) (full (n+j))) =
      cut ((4*n+3)+4) (four (full n) (full n))
    rw [cut_four, cut_four, ih]

/-- In a side arm, the marked pendant has at least one more fork than the
visible full fragment. The mark is therefore invisible at this radius. -/
theorem longer_pendant_prefix (n j : Nat) :
    cut (4*n+3) (pendant (n+1+j)) = cut (4*n+3) (full n) := by
  induction n generalizing j with
  | zero => simp only [Nat.zero_add, Nat.succ_add]; rfl
  | succ n ih =>
    rw [show 4*(n+1)+3 = (4*n+3)+4 by omega, show n+1+1+j = (n+1+j)+1 by omega]
    change cut ((4*n+3)+4) (four (pendant (n+1+j)) (full (n+1+j))) =
      cut ((4*n+3)+4) (four (full n) (full n))
    rw [cut_four, cut_four, ih, show n+1+j = n+(1+j) by omega, full_prefix]

/-- Each actual side branch in this spine is a full-size pendant. Truncating
every one of those side branches yields exactly the prescribed F sequence.
This is equality of entire trees, not just counts per level. -/
theorem ring_spine_prefix (n m : Nat) (hm : n ≤ m) (B : List Tree) :
    cut (4*n+3) (spine (fun _ => pendant m) (tip B) n) =
      cut (4*n+3) (spine full (tip B) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4*(n+1)+3 = (4*n+3)+4 by omega, spine, spine, cut_four, cut_four,
        ih (by omega)]
    have hs := longer_pendant_prefix n (m-(n+1))
    rw [show n+1+(m-(n+1)) = m by omega] at hs
    rw [hs]

private theorem cut_lower (d n : Nat) (tree : Tree) (hd : d ≤ n) :
    cut d (cut n tree) = cut d tree := by
  induction d generalizing n tree with
  | zero => cases n <;> cases tree <;> rfl
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases tree with
      | node z cs =>
        simp only [cut, List.map_map]
        congr 1
        exact List.map_congr_left (fun x _ => ih n x (by omega))

private theorem tip_invisible (n : Nat) (side : Nat → Tree) (A B : List Tree) :
    cut (4*n+2) (spine side (tip A) n) = cut (4*n+2) (spine side (tip B) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4*(n+1)+2 = (4*n+2)+4 by omega, spine, spine, cut_four, cut_four, ih]

/-- At k=n+1 sites the ring continuation and pendant have identical complete
prefixes for every arm radius below 4k−1 (through molecular sphere 4k−1). -/
theorem before_first_split (n d : Nat) (hd : d ≤ 4*n+2) (B : List Tree) :
    cut d (spine (fun _ => pendant n) (tip B) n) = cut d (pendant n) := by
  have le : d ≤ 4*n+3 := by omega
  rw [← cut_lower d (4*n+3) _ le, ring_spine_prefix n n le_rfl B,
      cut_lower _ _ _ le]
  unfold pendant
  rw [← cut_lower d (4*n+2) _ hd, tip_invisible n full B methyl, cut_lower _ _ _ hd]

/-- At the first possible deciding sphere, replacing just the marked
carbon's outward block by three H children reproduces the entire pendant. -/
theorem replace_tip_recovers_pendant (n : Nat) :
    cut (4*n+3) (spine (fun _ => pendant n) (tip methyl) n) =
      cut (4*n+3) (pendant n) := ring_spine_prefix n n le_rfl methyl

private def firstChild : Tree → Tree
  | .node _ (x::_) => x
  | .node _ [] => dup

private def follow : Nat → Tree → Tree
  | 0, x => x
  | d+1, x => follow d (firstChild x)

private theorem marked_parent (n : Nat) (side : Nat → Tree) (B : List Tree) :
    follow (4*n+2) (cut (4*n+3) (spine side (tip B) n)) = .node 6 (B.map (cut 0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4*(n+1)+3 = (4*n+3)+4 by omega,
        show 4*(n+1)+2 = (4*n+2)+4 by omega, spine, cut_four]
    exact ih

/-- At sphere 4k the full prefix differs exactly when the marked child
labels differ; any deeper substructure below those labels is invisible. -/
theorem first_split_iff (n : Nat) (A B : List Tree) :
    cut (4*n+3) (spine (fun _ => pendant n) (tip A) n) =
      cut (4*n+3) (spine full (tip B) n) ↔ A.map (cut 0) = B.map (cut 0) := by
  rw [ring_spine_prefix n n le_rfl A]
  constructor
  · intro he
    have h := congrArg (follow (4*n+2)) he
    rw [marked_parent, marked_parent] at h
    exact (HTree.node.inj h).2
  · intro h
    induction n with
    | zero =>
      change meth (meth (.node 6 (A.map (cut 0)))) = meth (meth (.node 6 (B.map (cut 0))))
      rw [h]
    | succ n ih =>
      rw [show 4*(n+1)+3 = (4*n+3)+4 by omega, spine, spine, cut_four, cut_four, ih]

/-- Raising one item raises the descending sorted list in the lexicographic
order, whatever the other siblings and however many other copies tie. -/
theorem sort_one_strict {α : Type*} [LinearOrder α] {x y : α} (h : x < y) (others : List α) :
    sortDesc (x::others) < sortDesc (y::others) := by
  have ins (s : List α) (hs : s.Pairwise (fun a b => b ≤ a)) :
      s.orderedInsert Desc x < s.orderedInsert Desc y := by
    induction s with
    | nil => exact List.Lex.rel h
    | cons b s ih =>
      have tail := (List.pairwise_cons.mp hs).2
      by_cases bx : b ≤ x
      · rw [List.orderedInsert_cons_of_le Desc _ (show Desc x b from bx),
            List.orderedInsert_cons_of_le Desc _ (show Desc y b from bx.trans h.le)]
        exact List.Lex.rel h
      · rw [List.orderedInsert_of_not_le Desc _ (show ¬Desc x b from bx)]
        by_cases by' : b ≤ y
        · rw [List.orderedInsert_cons_of_le Desc _ (show Desc y b from by')]
          rcases lt_or_eq_of_le by' with lt | rfl
          · exact List.Lex.rel lt
          · apply List.Lex.cons
            have eqn : s.orderedInsert Desc b = b::s := by
              cases s with
              | nil => rfl
              | cons c cs =>
                exact List.orderedInsert_cons_of_le Desc _ ((List.pairwise_cons.mp hs).1 c (by simp))
            simpa only [eqn] using ih tail
        · rw [List.orderedInsert_of_not_le Desc _ (show ¬Desc y b from by')]
          exact List.Lex.cons (ih tail)
  exact ins (sortDesc others) (sortDesc_pairwise others)

/-- The same strict improvement holds inside any fixed-width row, with
arbitrary preceding and following slots. A vacant slot is encoded by zero. -/
theorem row_context_strict {α : Type*} [LinearOrder α] {a b : List α} (ab : a < b)
    (len : a.length = b.length) (u v : List α) : u ++ (a ++ v) < u ++ (b ++ v) := by
  have inner : a ++ v < b ++ v := by
    change List.Lex (· < ·) a b at ab
    induction ab with
    | nil => simp at len
    | rel h => exact List.Lex.rel h
    | cons _ ih => exact List.Lex.cons (ih (by simpa using len))
  induction u with
  | nil => exact inner
  | cons _ _ ih => exact List.Lex.cons ih

/-- With no vacant/real tie, the three possible fully padded blocks are
strictly ordered even after re-ranking among any set of other parent blocks. -/
theorem sorted_carbon_blocks (others : List (List Nat)) :
    sortDesc ([0,0,0]::others) < sortDesc ([1,1,1]::others) ∧
    sortDesc ([1,1,1]::others) < sortDesc ([6,6,1]::others) :=
  ⟨sort_one_strict (by decide) others, sort_one_strict (by decide) others⟩


/-- The actual ring arm truncated through molecular sphere 4(n+1). -/
def ringBoundary (n : Nat) (B : List Tree) : Tree :=
  cut (4*n+3) (spine (fun _ => pendant n) (tip B) n)

private def Above (s t : Tree) := ∀ p, labelAt s p ≤ labelAt t p

private theorem above_child (z : Nat) (rest : List Tree) {s t : Tree} (h : Above s t) :
    Above (.node z (s::rest)) (.node z (t::rest)) := by
  intro p
  cases p with
  | nil => rfl
  | cons i p =>
    cases i with
    | zero => exact h p
    | succ i => simp only [labelAt, List.getElem?_cons_succ]; rfl

private theorem boundary_above (n : Nat) {A B : List Tree}
    (h : Above (.node 6 (A.map (cut 0))) (.node 6 (B.map (cut 0)))) :
    Above (ringBoundary n A) (ringBoundary n B) := by
  unfold ringBoundary
  rw [ring_spine_prefix n n le_rfl, ring_spine_prefix n n le_rfl]
  induction n with
  | zero => exact above_child _ _ (above_child _ _ h)
  | succ n ih =>
    rw [show 4*(n+1)+3 = (4*n+3)+4 by omega, spine, spine, cut_four, cut_four]
    exact above_child _ _ (above_child _ _ (above_child _ _ (above_child _ _ ih)))

private theorem tip_orders :
    Above (.node 6 (entered.map (cut 0))) (.node 6 (methyl.map (cut 0))) ∧
    Above (.node 6 (methyl.map (cut 0))) (.node 6 (fresh.map (cut 0))) := by
  constructor
  · intro p
    cases p with
    | nil => rfl
    | cons i p => exact bot_le
  · intro p
    cases p with
    | nil => rfl
    | cons i p =>
      cases i with
      | zero => cases p <;> first | decide | rfl
      | succ i =>
        cases i with
        | zero => cases p <;> first | decide | rfl
        | succ i => cases i <;> rfl

private theorem boundary_slot (n : Nat) (B : List Tree) :
    labelAt (ringBoundary n B) (List.replicate (4*n+3) 0) =
      labelAt (.node 6 (B.map (cut 0))) [0] := by
  unfold ringBoundary
  rw [ring_spine_prefix n n le_rfl]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4*(n+1)+3 = (4*n+3)+4 by omega, spine, cut_four]
    simpa only [List.replicate_succ, four, meth, proximal, labelAt,
      List.getElem?_cons_zero] using ih

private theorem word_strict {I α : Type*} [LinearOrder α] {f g : I → α}
    (weak : ∀ i, f i ≤ g i) {i : I} (strict : f i < g i) (L : List I) (mem : i ∈ L) :
    L.map f < L.map g := by
  induction L with
  | nil => simp at mem
  | cons a L ih =>
    rcases lt_or_eq_of_le (weak a) with lt | eqn
    · exact List.Lex.rel lt
    · have inside : i ∈ L := (List.mem_cons.mp mem).resolve_left
        (fun e => (ne_of_lt strict) (e ▸ eqn))
      simp only [List.map_cons, eqn]
      exact List.Lex.cons (ih inside)

/-- For every common addressing of the deciding sphere that visits the
distinguishing slot, the *actual word of labels* strictly increases from the
entered arm to the pendant and from the pendant to the fresh arm. Other slots
may precede or follow the changed parent in any order. `labelAt` is the
production hierarchy's dense-address lookup with bottom at vacant slots. -/
theorem boundary_reading_strict (n : Nat) (slots : List (List Nat))
    (covers : List.replicate (4*n+3) 0 ∈ slots) :
    slots.map (labelAt (ringBoundary n entered)) <
      slots.map (labelAt (cut (4*n+3) (pendant n))) ∧
    slots.map (labelAt (cut (4*n+3) (pendant n))) <
      slots.map (labelAt (ringBoundary n fresh)) := by
  have same : ringBoundary n methyl = cut (4*n+3) (pendant n) := replace_tip_recovers_pendant n
  rw [← same]
  constructor
  · apply word_strict (boundary_above n tip_orders.1) _ slots covers
    rw [boundary_slot, boundary_slot]
    decide
  · apply word_strict (boundary_above n tip_orders.2) _ slots covers
    rw [boundary_slot, boundary_slot]
    decide

/-- Re-ranking independently over the same finite nonempty set of legal
addressings preserves both strict comparisons. Membership of the address set
is the only prior-sphere information this result needs. -/
theorem best_boundary_reading_strict (n : Nat) (layouts : Finset (List (List Nat)))
    (hn : layouts.Nonempty)
    (complete : ∀ L ∈ layouts, List.replicate (4*n+3) 0 ∈ L) :
    let best := fun t : Tree => (layouts.image (fun L => L.map (labelAt t))).max' (hn.image _)
    best (ringBoundary n entered) < best (cut (4*n+3) (pendant n)) ∧
    best (cut (4*n+3) (pendant n)) < best (ringBoundary n fresh) := by
  dsimp only
  have lift (t u : Tree) (h : ∀ L ∈ layouts, L.map (labelAt t) < L.map (labelAt u)) :
      (layouts.image (fun L => L.map (labelAt t))).max' (hn.image _) <
        (layouts.image (fun L => L.map (labelAt u))).max' (hn.image _) := by
    obtain ⟨L, hL, he⟩ := Finset.mem_image.mp
      (Finset.max'_mem (layouts.image (fun L => L.map (labelAt t))) _)
    rw [← he]
    exact (h L hL).trans_le (Finset.le_max' (layouts.image (fun M => M.map (labelAt u))) _ (Finset.mem_image.mpr ⟨L,hL,rfl⟩))
  exact ⟨lift _ _ (fun L hL => (boundary_reading_strict n L (complete L hL)).1),
    lift _ _ (fun L hL => (boundary_reading_strict n L (complete L hL)).2)⟩


assert_kernel_only TetraStereo.Combinatorics.MarkedPolyenePrefix.boundary_reading_strict
assert_kernel_only TetraStereo.Combinatorics.MarkedPolyenePrefix.best_boundary_reading_strict
assert_kernel_only TetraStereo.Combinatorics.MarkedPolyenePrefix.full_prefix
assert_kernel_only TetraStereo.Combinatorics.MarkedPolyenePrefix.longer_pendant_prefix
assert_kernel_only TetraStereo.Combinatorics.MarkedPolyenePrefix.ring_spine_prefix
assert_kernel_only TetraStereo.Combinatorics.MarkedPolyenePrefix.before_first_split
assert_kernel_only TetraStereo.Combinatorics.MarkedPolyenePrefix.replace_tip_recovers_pendant
assert_kernel_only TetraStereo.Combinatorics.MarkedPolyenePrefix.first_split_iff
assert_kernel_only TetraStereo.Combinatorics.MarkedPolyenePrefix.sort_one_strict
assert_kernel_only TetraStereo.Combinatorics.MarkedPolyenePrefix.row_context_strict
assert_kernel_only TetraStereo.Combinatorics.MarkedPolyenePrefix.sorted_carbon_blocks

end TetraStereo.Combinatorics.MarkedPolyenePrefix
