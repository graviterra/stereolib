import TetraStereo.Engine.RingAlkeneRefinement

/-! Relative disposition of the ends of an exterior bridge across C=C.
The Gold Book's betweenanene class is defined by trans attachment of
each bridge. This observable survives a simultaneous swap of both arms. -/
namespace TetraStereo.Engine.RingBridgeDisposition
open OneCenter RawMolecule RingAlkeneRefinement

inductive Disposition where
  | cis | trans
  deriving DecidableEq, Repr

/-- Entry (i,j) means that carriers i and j are connected after deleting
both alkene endpoints. False denotes the first carrier at each end. -/
abbrev Links := Bool → Bool → Bool

def links (m : RawMolecule) (f : RingAlkeneRefinement.Frame) : Links :=
  let edges := m.bonds.filterMap fun b =>
    if [f.p,f.q].contains b.source || [f.p,f.q].contains b.target then none else some (b.source,b.target)
  let fromA := edgeComponent edges (edges.length+1) [f.a] [f.a]
  let fromB := edgeComponent edges (edges.length+1) [f.b] [f.b]
  fun i j => (if i then fromB else fromA).contains (if j then f.d else f.c)

/-- Read one or two distinct bridges. Cross-connected carriers do not
identify a unique pairing; disconnected pendants supply no evidence. -/
def classify (s : Links) (face : Bool) : Option Disposition :=
  let parallel := s false false || s true true
  let crossed := s false true || s true false
  if parallel == crossed then none else some (if parallel == face then .cis else .trans)

def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (p q : Nat) : Option Disposition := do
  let f ← frame m g p q
  classify (links m f) f.face

/-- Choose a physical reference carrier using its directional mark or the
opposite of its geminal neighbour's mark. Redundant marks must agree. -/
private def carrierSide? (s : StereobondSemantics) (p a b : Nat) : Option DirectionalBondMarker :=
  match s.substituentSideMarker? p a, s.substituentSideMarker? p b with
  | some x,some y => if x == y.flip then some x else none
  | some x,none => some x
  | none,some y => some y.flip
  | none,none => none

/-- Keep directional information before normalizing bonds to their
constitutional orders. The named ends can be supplied in either order. -/
def fromDirected? (raw : RawMolecule) (p q : Nat) : Option Disposition := do
  let marks := stereobondSemantics raw
  let m := ({raw with bonds := raw.bonds.map (fun b =>
    if b.kind.directional?.isSome then {b with kind := .single} else b)} : RawMolecule).withExplicitHydrogens
  guard (RingAlkeneConfiguration.supportedWithIsotopes m && m.atomZAt p == 6 && m.atomZAt q == 6 &&
    m.bondOrder p q == 2)
  let [a,b] := (m.writtenNeighbors p).erase q | none
  let [c,d] := (m.writtenNeighbors q).erase p | none
  let face := (← carrierSide? marks p a b) == (← carrierSide? marks q c d)
  return ← classify (links m ⟨p,q,a,b,c,d,face⟩) face

/-- Read the bridge disposition of a monoalkene directly from OpenSMILES. -/
def fromSmiles? (input : String) : Option Disposition := do
  let m ← (parseOpenSMILES input).toOption
  let [axis] := m.bonds.filter (·.kind == .double) | none
  fromDirected? m axis.source axis.target

/-- Changing either local carrier order changes the indexing of both the
observed side and the connectivity table. Their comparison is invariant. -/
theorem reindex (s : Links) (face l r : Bool) :
    classify (fun i j => s (xor i l) (xor j r)) (xor (xor face l) r) = classify s face := by
  cases l <;> cases r <;> cases face <;> unfold classify <;>
    simp only [Bool.xor_false,Bool.xor_true,Bool.not_true,Bool.not_false] <;>
    cases s false false <;> cases s false true <;> cases s true false <;> cases s true true <;> rfl

theorem transpose (s : Links) (face : Bool) :
    classify (fun i j => s j i) face = classify s face := by simp [classify,Bool.or_comm]

/-- For a pair of bridges giving a bijection of the two sets of ends, any
symmetry preserving connectivity must exchange either both arm pairs or neither. -/
theorem coupled_swaps (orientation l r : Bool)
    (preserves : ∀ i j : Bool, (xor i j == orientation) = (xor (xor i l) (xor j r) == orientation)) :
    l = r := by
  have h := preserves false false
  cases orientation <;> cases l <;> cases r <;> simp_all

end TetraStereo.Engine.RingBridgeDisposition
assert_kernel_only TetraStereo.Engine.RingBridgeDisposition.reindex
assert_kernel_only TetraStereo.Engine.RingBridgeDisposition.transpose
assert_kernel_only TetraStereo.Engine.RingBridgeDisposition.coupled_swaps

namespace TetraStereo.Engine
/-- Relative cis/trans attachment of one or two distinguishable exterior
paths, including bridges with constitutionally equivalent carrier pairs. -/
abbrev ringBridgeDisposition? := RingBridgeDisposition.fromRaw?
/-- Read relative bridge geometry directly from a directional monoalkene SMILES. -/
abbrev ringBridgeDispositionFromSmiles? := RingBridgeDisposition.fromSmiles?
end TetraStereo.Engine
