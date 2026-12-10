import Std

namespace TetraStereo.Combinatorics.MultipleBondRootTransport

/-- A bond with an orientation chosen by a traversal. A single bond has zero extra copies. -/
structure Bond (α : Type) where
  tail : α
  head : α
  extra : Nat

def Bond.reverse (b : Bond α) : Bond α := ⟨b.head, b.tail, b.extra⟩

/-- An individual duplicate is distinguished by its bond identifier, its attachment
atom and its index within the copies at that end. -/
inductive Node (α : Type) where
  | real (a : α)
  | copy (id : Nat) (atAtom : α) (index : Nat)
  deriving DecidableEq

/-- Symmetric adjacency after expanding one oriented bond. Real and duplicate
neighbours stay distinguishable even if their atomic numbers coincide. -/
def contributes (id : Nat) (b : Bond α) : Node α → Node α → Prop
  | .real x, .real y => (x = b.tail ∧ y = b.head) ∨ (x = b.head ∧ y = b.tail)
  | .real x, .copy j a k | .copy j a k, .real x =>
      id = j ∧ x = a ∧ k < b.extra ∧ (a = b.tail ∨ a = b.head)
  | .copy .., .copy .. => False

theorem reverse_contributes (id : Nat) (b : Bond α) (x y : Node α) :
    contributes id b.reverse x y ↔ contributes id b x y := by
  cases x <;> cases y <;> simp [contributes, Bond.reverse, or_comm]

/-- If a bond changes direction during rerooting, the copy at a given endpoint
still has the label of the same opposite endpoint. -/
def represents (id : Nat) (b : Bond α) (j : Nat) (a : α) (k : Nat) (label : α) : Prop :=
  id = j ∧ k < b.extra ∧
    ((a = b.tail ∧ label = b.head) ∨ (a = b.head ∧ label = b.tail))

theorem reverse_represents (id : Nat) (b : Bond α) (j : Nat) (a : α) (k : Nat) (l : α) :
    represents id b.reverse j a k l ↔ represents id b j a k l := by
  simp [represents, Bond.reverse, or_comm]

/-- The root may change the direction of any subset of the bonds. -/
def orient (bonds : Nat → Option (Bond α)) (flip : Nat → Bool) (i : Nat) :=
  (bonds i).map fun b => if flip i then b.reverse else b

def adjacent (bonds : Nat → Option (Bond α)) (x y : Node α) : Prop :=
  ∃ i b, bonds i = some b ∧ contributes i b x y

theorem orient_adjacent (bonds : Nat → Option (Bond α)) (flip : Nat → Bool) (x y : Node α) :
    adjacent (orient bonds flip) x y ↔ adjacent bonds x y := by
  constructor
  · rintro ⟨i, b, hi, h⟩
    cases he : bonds i with
    | none => simp [orient, he] at hi
    | some e =>
      cases hf : flip i <;> simp [orient, he, hf] at hi <;> subst b
      · exact ⟨i, e, he, h⟩
      · exact ⟨i, e, he, (reverse_contributes ..).mp h⟩
  · rintro ⟨i, b, hi, h⟩
    cases hf : flip i
    · exact ⟨i, b, by simp [orient, hi, hf], h⟩
    · exact ⟨i, b.reverse, by simp [orient, hi, hf], (reverse_contributes ..).mpr h⟩

/-- A branch addressed from a donor by the successive visited nodes. -/
def follows (bonds : Nat → Option (Bond α)) (start : Node α) : List (Node α) → Prop
  | [] => True
  | next :: rest => adjacent bonds start next ∧ follows bonds next rest

/-- Every addressed branch survives a change of edge orientation, including
branches ending at an indexed duplicate. This applies in particular to the
unique simple paths of an acyclic skeleton when its root is changed. -/
theorem orient_follows (bonds : Nat → Option (Bond α)) (flip : Nat → Bool)
    (start : Node α) (path : List (Node α)) :
    follows (orient bonds flip) start path ↔ follows bonds start path := by
  induction path generalizing start with
  | nil => rfl
  | cons next rest ih => simp only [follows, orient_adjacent, ih]

end TetraStereo.Combinatorics.MultipleBondRootTransport

namespace TetraStereo.Combinatorics.MultipleBondRootTransport

/-- The three columns are sorted atomic numbers of the children of the
unique continuing carbon, with 0 in a vacant slot. -/
structure CarbonRow where
  first : Nat
  second : Nat
  third : Nat
  deriving Ord

def methyleneRow : CarbonRow := ⟨6, 1, 1⟩
def forkRow : CarbonRow := ⟨6, 6, 1⟩
def coreRow (full : Bool) : CarbonRow := ⟨6, 6, if full then 6 else 0⟩

/-- Lexicographic comparison through the first unequal carbon row. A
methylene prefix can be arbitrarily long on either side. -/
def compareSpacers (full : Bool) : Nat → Nat → Ordering
  | 0, 0 => compare (coreRow full) forkRow
  | 0, _ + 1 => compare (coreRow full) methyleneRow
  | _ + 1, 0 => compare methyleneRow forkRow
  | p + 1, q + 1 => compareSpacers full p q

theorem compareSpacers_cases (full : Bool) (p q : Nat) :
    compareSpacers full p q =
      if p < q then .gt else if q < p then .lt else if full then .gt else .lt := by
  induction p generalizing q with
  | zero => cases q <;> cases full <;> rfl
  | succ p ih =>
    cases q with
    | zero => cases full <;> rfl
    | succ q => simpa only [compareSpacers, Nat.succ_lt_succ_iff] using ih q

/-- Exactly the equal spacer lengths let the core-copy policy decide the donor order. -/
theorem core_policy_changes_order_iff (p q : Nat) :
    compareSpacers true p q ≠ compareSpacers false p q ↔ p = q := by
  rw [compareSpacers_cases, compareSpacers_cases]
  by_cases hp : p < q
  · simp [hp, Nat.ne_of_lt hp]
  · by_cases hq : q < p
    · simp [hp, hq, Nat.ne_of_gt hq]
    · have heq : p = q := by omega
      subst q
      simp

end TetraStereo.Combinatorics.MultipleBondRootTransport
