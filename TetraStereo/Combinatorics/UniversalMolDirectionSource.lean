import TetraStereo.Combinatorics.UniversalMolInput

/-!
# Provenance of directional bonds and double bonds

Hydrogen insertion can change the position of a written bond in the full bond
list. Its position in each filtered list below is preserved, even for a ring
bond whose slot was reserved when the digit opened. A slash written on the
closing digit is viewed from the closing atom. The parser stores the reverse
orientation in the reserved slot. Reading the side at that atom undoes exactly
this reversal.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection
open OneCenter

def markers (m : RawMolecule) : List RawBond :=
  m.bonds.filter fun e => e.kind.directional?.isSome

def axes (m : RawMolecule) : List RawBond :=
  m.bonds.filter fun e => e.kind == .double

/-- Read a slash relative to one of its endpoints. As with
`StereobondAnnotation.sideMarkerAt`, the caller must establish incidence. -/
def side (e : RawBond) (a : ℕ) : Option Bool :=
  e.kind.directional?.map fun t => if e.source == a then t else !t

section Hydrogen
open RawMolecule

/-- Filtering after either kind of insertion preserves the old order. A
permutation guarantee alone would not suffice. -/
private theorem inserted (p q : RawBond → Bool) (extra : List RawBond)
    (h : extra.filter p = []) (xs : List RawBond) :
    (∀ ys, insertAfterFirst q extra xs = some ys → ys.filter p = xs.filter p) ∧
    (∀ ys, insertBeforeFirst q extra xs = some ys → ys.filter p = xs.filter p) := by
  induction xs with
  | nil => simp [insertAfterFirst,insertBeforeFirst]
  | cons x xs ih =>
    have keep (o : Option (List RawBond))
        (ho : ∀ ys, o = some ys → ys.filter p = xs.filter p)
        (ys : List RawBond) (eq : o.map (fun zs => x :: zs) = some ys) :
        ys.filter p = (x :: xs).filter p := by
      cases o with
      | none => contradiction
      | some zs =>
        cases eq
        simp only [List.filter_cons,ho zs rfl]
    cases tag : q x with
    | true =>
      simp [insertAfterFirst,insertBeforeFirst,tag,List.filter_append,h,List.filter_cons]
    | false =>
      simp only [insertAfterFirst,insertBeforeFirst,tag,Bool.false_eq_true,if_false]
      exact ⟨keep _ ih.1,keep _ ih.2⟩

private theorem splice (p : RawBond → Bool) (pred : Option (Option ℕ))
    (xs : List RawBond) (i : ℕ) (extra : List RawBond) (h : extra.filter p = []) :
    (spliceHydrogenBondsWithPredecessor pred xs i extra).filter p = xs.filter p := by
  have fallback : (xs ++ extra).filter p = xs.filter p := by simp [h]
  have get (o : Option (List RawBond)) (ho : ∀ ys, o = some ys → ys.filter p = xs.filter p) :
      (o.getD (xs ++ extra)).filter p = xs.filter p := by
    cases o with
    | none => exact fallback
    | some ys => exact ho ys rfl
  have ins := fun q => inserted p q extra h xs
  unfold spliceHydrogenBondsWithPredecessor
  split
  · rfl
  rcases pred with _ | (_ | parent)
  · change (spliceHydrogenBonds xs i extra).filter p = xs.filter p
    unfold spliceHydrogenBonds
    split
    · rfl
    split
    · exact (ins (fun b => b.target == i)).1 _ ‹_›
    split
    · exact (ins (fun b => b.source == i)).2 _ ‹_›
    exact fallback
  · exact get _ (ins (fun b => b.source == i || b.target == i)).2
  · exact get _ (ins (fun b => b.source == parent && b.target == i)).1

/-- All raw bond subsequences that reject generated single bonds are stable.
No valence, connectivity or acyclicity hypothesis is needed. -/
theorem filter_expanded (m : RawMolecule) (p : RawBond → Bool)
    (reject : ∀ i j, p ⟨i,j,.single⟩ = false) :
    m.withExplicitHydrogens.bonds.filter p = m.bonds.filter p := by
  suffices ∀ (ids : List ℕ) (s : HydrogenExpansionState),
      (ids.foldl (withExplicitHydrogensStep m) s).2.1.filter p = s.2.1.filter p from
    this (List.range m.atomCount) (initialHydrogenExpansionState m)
  intro ids
  induction ids with
  | nil => intro s; rfl
  | cons i ids ih =>
    intro s
    rw [List.foldl_cons,ih]
    simp only [withExplicitHydrogensStep]
    split
    · rfl
    apply splice
    apply List.filter_eq_nil_iff.mpr
    intro b hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    simp [reject]

theorem markers_expanded (m : RawMolecule) : markers m.withExplicitHydrogens = markers m :=
  filter_expanded m (fun e => e.kind.directional?.isSome) (fun _ _ => rfl)

theorem axes_expanded (m : RawMolecule) : axes m.withExplicitHydrogens = axes m :=
  filter_expanded m (fun e => e.kind == .double) (fun _ _ => rfl)

end Hydrogen

def asMarker (t : Bool) : DirectionalBondMarker := if t then .up else .down

theorem side_marker (e : RawBond) (a : ℕ) (t : Bool) (tag : e.kind.directional? = some t) :
    (side e a).map asMarker =
      some ((⟨e.source,e.target,asMarker t⟩ : StereobondAnnotation).sideMarkerAt a) := by
  cases t <;> cases h : e.source == a <;>
    simp [side,tag,h,StereobondAnnotation.sideMarkerAt,asMarker]

/-- The expanded reader agrees with the original parser's annotation reader,
including both endpoints and order. The identity holds even if the list
contains records not incident to `a`, where both readers use the flip branch. -/
theorem source_sides (m : RawMolecule) (a : ℕ) :
    ((markers m.withExplicitHydrogens).filterMap fun e =>
        (side e a).map fun t => (e.source,e.target,asMarker t)) =
      ((stereobondSemantics m).directionalBonds.map fun d =>
        (d.source,d.target,d.sideMarkerAt a)) := by
  rw [markers_expanded]
  unfold markers stereobondSemantics
  dsimp only
  induction m.bonds with
  | nil => rfl
  | cons e es ih =>
    cases h : e.kind.directional? with
    | none => simp [h,ih]
    | some t =>
      cases t <;> by_cases ha : e.source = a <;>
        simp [side,asMarker,StereobondAnnotation.sideMarkerAt] at ih <;>
        simp [h,ha,side,asMarker,StereobondAnnotation.sideMarkerAt,ih]

/-- Selected ligand comparison only. This does not choose CIP senior ligands. -/
theorem marker_comparison (x y : Bool) :
    StereobondSemantics.stereoFromDirectionalMarkers (asMarker x) (asMarker y) =
      if x == y then .Z else .E := by
  cases x <;> cases y <;> rfl

theorem side_reversed (e : RawBond) (a : ℕ) (distinct : e.source ≠ e.target)
    (inc : a = e.source ∨ a = e.target) :
    side ⟨e.target,e.source,e.kind.reversed⟩ a = side e a := by
  rcases inc with rfl | rfl <;> cases h : e.kind <;>
    simp [side,distinct,Ne.symm distinct,h,ParsedBondKind.reversed,ParsedBondKind.directional?]

/-- A token at the second digit determines the stored kind, and a token at
the first digit must agree after reversal. -/
theorem ring_right (s : ParseState) (o : RingOpening) (i : ℕ) (k b : ParsedBondKind)
    (right : s.pendingBond? = some k) :
    s.resolveRingBondKind o i = .ok b ↔
      (o.bond? = none ∨ o.bond? = some k.reversed) ∧ b = k.reversed := by
  cases h : o.bond? with
  | none => simp [ParseState.resolveRingBondKind,right,h,eq_comm]
  | some left =>
    by_cases eq : left = k.reversed <;>
      simp [ParseState.resolveRingBondKind,right,h,eq,eq_comm]

/-- A successfully read closing token occurs in the slot of the opening
digit. Recover exactly the side written at the closing atom. -/
theorem closed_slot (s s' : ParseState) (o : RingOpening) (digit i : ℕ) (k : ParsedBondKind)
    (current : s.current? = some i) (opening : s.findRing? digit = some o)
    (right : s.pendingBond? = some k) (distinct : o.atom ≠ i)
    (slot : o.bondIndex < s.bonds.length) (ok : s.handleRingDigit digit = .ok s') :
    (o.bond? = none ∨ o.bond? = some k.reversed) ∧
      s'.bonds[o.bondIndex]? = some ⟨o.atom,i,k.reversed⟩ ∧
      (s'.bonds[o.bondIndex]?.bind fun e => side e i) = k.directional? := by
  unfold ParseState.handleRingDigit at ok
  rw [current,opening] at ok
  cases h : s.resolveRingBondKind o i with
  | error err => simp [h,bind,Except.bind] at ok
  | ok b =>
    obtain ⟨consistent,rfl⟩ := (ring_right s o i k b right).mp h
    simp [h,bind,Except.bind] at ok
    subst s'
    refine ⟨consistent,?_,?_⟩
    · simp [slot]
    · cases k <;> simp [slot,side,distinct,ParsedBondKind.reversed,ParsedBondKind.directional?]

assert_kernel_only filter_expanded
assert_kernel_only markers_expanded
assert_kernel_only axes_expanded
assert_kernel_only side_marker
assert_kernel_only source_sides
assert_kernel_only marker_comparison
assert_kernel_only side_reversed
assert_kernel_only ring_right
assert_kernel_only closed_slot

end TetraStereo.Combinatorics.UniversalStereo.MolDirection
