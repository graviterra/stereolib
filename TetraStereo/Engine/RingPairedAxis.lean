import TetraStereo.Engine.RingChemicalPriority
import TetraStereo.OneCenter.CIPBlueBookConformance

/-! Two mirror-related CHMe attachments adjacent to a double-bond endpoint.
Their connecting chain may contain any palindromic sequence of CH₂ and CMe₂. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingPairedAxis
open OneCenter CertifiedLocalizedCIPInput
open LocalizedGenericMarkedRecalculation (Geometry readback? mirror)

private def neighbors (m : RawMolecule) (x z : Nat) :=
  (m.writtenNeighbors x).filter fun n => m.atomZAt n == z

private def methyl (m : RawMolecule) (x : Nat) :=
  m.atomZAt x == 6 && (neighbors m x 1).length == 3

structure Attachment where
  atom : Nat
  onward : Nat
  me : Nat
  h : Nat

private def attachment? (m : RawMolecule) (p x : Nat) : Option Attachment := do
  let [h] := neighbors m x 1 | none
  let outside := (neighbors m x 6).erase p
  let ([me],[onward]) := outside.partition (methyl m) | none
  return ⟨x,onward,me,h⟩

/-- Read the chain between the marks with both marks and the axis root excluded
from its interior. A bit records whether this position bears two methyl groups. -/
private def segment? (m : RawMolecule) (stop : Nat) :
    Nat → List Nat → Nat → Nat → Option (List (Nat × Bool) × Nat)
  | 0, _, _, _ => none
  | fuel+1, seen, prev, x => do
    if x == stop then return ([],prev)
    guard (!seen.contains x)
    let (ms,forward) := ((neighbors m x 6).erase prev).partition (methyl m)
    let [next] := forward | none
    let hs := (neighbors m x 1).length
    guard ((hs == 2 && ms.isEmpty) || (hs == 0 && ms.length == 2))
    let (chain,last) ← segment? m stop fuel (x::seen) x next
    return ((x,!ms.isEmpty)::chain,last)

private def numbers (m : RawMolecule) (cs : List CanonicalRerootCursor) :=
  (cs.map fun c => m.atomZAt c.node.atom).insertionSort (· ≥ ·)

/-- Read the immediate ligand rows of the actual rerooted occurrence. At the
alkene root the real internal partner is excluded and its multiple-bond copy
retained. The vacant position contributes zero. -/
private def rows? (m : RawMolecule) (p q : Nat) (a : Attachment) :
    Option (List Nat × List Nat) := do
  let focus ← RingChemicalPriority.occurrence? m [p,a.atom]
  let arms := occurrenceLigandCursors m focus
  let get := fun x => arms.find? fun c => c.node.atom == x
  let back ← get p
  guard (back.node == canonicalCenterRoot p && m.bondOrder p q == 2)
  let (inside,rest) := (back.children m).partition fun c =>
    c.node.atom == q && c.node.provenance == .realAtom
  guard (inside.length == 1 && rest.length == 2)
  let onward ← get a.onward
  let me ← get a.me
  guard (numbers m (me.children m) == [1,1,1])
  return (numbers m rest ++ [0], numbers m (onward.children m))

/-- The internal alkene ligand leaves [C,C,0] on rerooting. An onward CH₂
loses with [C,H,H], whereas a quaternary carbon wins with [C,C,C]. Both
carbon rows outrank methyl [H,H,H]. These are strict Rule 1a comparisons. -/
theorem reroot_order (geminal : Bool) :
    let onward : List Nat := if geminal then [6,6,6] else [6,1,1]
    compare [6,6,0] onward = (if geminal then .lt else .gt) ∧
      compare onward [1,1,1] = .gt ∧ compare [6,6,0] [1,1,1] = .gt := by
  cases geminal <;> decide

private def frame? (m : RawMolecule) (p q : Nat) (a : Attachment) (geminal : Bool) :
    Option (List Nat) := do
  let rows ← rows? m p q a
  guard (rows == ([6,6,0],if geminal then [6,6,6] else [6,1,1]))
  return if geminal then [a.onward,p,a.me,a.h] else [p,a.onward,a.me,a.h]

/-- In the opposite traversal the returning axis atom is a ring duplicate.
Read its provenance and the two real carbon rows at this occurrence. -/
private def farRows (m : RawMolecule) (path : List Nat) (p : Nat) (a : Attachment)
    (geminal : Bool) : Bool := (Option.isSome <| do
  let focus ← RingChemicalPriority.occurrence? m path
  let arms := occurrenceLigandCursors m focus
  let get := fun x => arms.find? fun c => c.node.atom == x
  let dup ← get p
  let .ringDuplicate _ := dup.node.provenance | none
  let onward ← get a.onward
  let me ← get a.me
  guard ((dup.children m).isEmpty && numbers m (me.children m) == [1,1,1] &&
    numbers m (onward.children m) == (if geminal then [6,6,6] else [6,1,1])))

/-- Rerooting the distal occurrence exchanges one pair in a geminal row and
applies a three-cycle in a methylene row. This holds for singular geometry too. -/
theorem far_hand (g : Geometry) (p onward me h : Nat) (geminal : Bool) :
    readback? g [onward,me,p,h] =
      (readback? g (if geminal then [onward,p,me,h] else [p,onward,me,h])).map
        (fun hand => if geminal then hand.swap else hand) := by
  cases geminal with
  | true => exact LocalizedMarkedTerminalGaugeSwap.readback_swap23 g onward p me h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [LocalizedMarkedTerminalGaugeSwap.readback_swap23 g onward p me h,
      LocalizedMarkedTerminalGaugeSwap.readback_swap12 g p onward me h]
    cases readback? g [p,onward,me,h] with
    | none => rfl
    | some hand => cases hand <;> rfl

/-- The same distal permutation acts on both arms. The rooted descriptor
pairs therefore tie under Rule 4b even when the distal hands both invert. -/
theorem paired_rule4b (l r : RS) (geminal : Bool) :
    BlueBookP92.rule4bPairDecision
      (if l == (if geminal then r.swap else r) then .like else .unlike)
      (if r == (if geminal then l.swap else l) then .like else .unlike) = .eq := by
  cases l <;> cases r <;> cases geminal <;> decide

structure Pair where
  a : Nat
  b : Nat
  left : List Nat
  right : List Nat

/-- A molecular witness ties both priority frames to the palindromic chain,
its two physical neighbours, and the actual distal closure in each traversal. -/
inductive Realizes (m : RawMolecule) (p q : Nat) : Pair → Prop where
  | chain {a b : Nat} {x y : Attachment} {chain : List (Nat × Bool)} {endAtom : Nat}
      {geminal : Bool} {left right : List Nat}
      (arms : (neighbors m p 6).erase q = [a,b])
      (leftSite : attachment? m p a = some x) (rightSite : attachment? m p b = some y)
      (interior : segment? m b (m.atomCount+1) [p,a] a x.onward = some (chain,endAtom))
      (start : (chain.map Prod.snd).head? = some geminal)
      (finish : endAtom = y.onward) (palindrome : chain.map Prod.snd = (chain.map Prod.snd).reverse)
      (farRight : farRows m ([p,a] ++ chain.map Prod.fst ++ [b]) p y geminal = true)
      (farLeft : farRows m ([p,b] ++ (chain.map Prod.fst).reverse ++ [a]) p x geminal = true)
      (nearLeft : frame? m p q x geminal = some left)
      (nearRight : frame? m p q y geminal = some right) : Realizes m p q ⟨a,b,left,right⟩

private def verifiedPair? (m : RawMolecule) (p q : Nat) :
    Option {pair : Pair // Realizes m p q pair} := do
  match ns : (neighbors m p 6).erase q with
  | [a,b] => do
    let ⟨x,hx⟩ ← (attachment? m p a).attach
    let ⟨y,hy⟩ ← (attachment? m p b).attach
    let ⟨(chain,last),hc⟩ ← (segment? m b (m.atomCount+1) [p,a] a x.onward).attach
    let word := chain.map Prod.snd
    let atoms := chain.map Prod.fst
    let ⟨first,hs⟩ ← word.head?.attach
    if h : last = y.onward ∧ word = word.reverse ∧
        farRows m ([p,a] ++ atoms ++ [b]) p y first ∧
        farRows m ([p,b] ++ atoms.reverse ++ [a]) p x first then
      let ⟨l,hl⟩ ← (frame? m p q x first).attach
      let ⟨r,hr⟩ ← (frame? m p q y first).attach
      return ⟨⟨a,b,l,r⟩,.chain ns hx hy hc hs h.1 h.2.1 h.2.2.1 h.2.2.2 hl hr⟩
    none
  | _ => none

def pair? (m : RawMolecule) (p q : Nat) := (verifiedPair? m p q).map Subtype.val

theorem pair_realizes {m : RawMolecule} {p q : Nat} {x : Pair}
    (ok : pair? m p q = some x) : Realizes m p q x := by
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact w.property

/-- Outer failure means a geometric reading failed. Inner equality means the
chain reversal preserves both local hands. Opposite hands choose the R arm. -/
def Pair.selection? (pair : Pair) (g : Geometry) : Option (Option Bool) := do
  let x ← readback? g pair.left
  let y ← readback? g pair.right
  return if x == y then none else some (x == .R)

theorem selection_exact (pair : Pair) (g : Geometry) :
    pair.selection? g = some none ↔
      ∃ h, readback? g pair.left = some h ∧ readback? g pair.right = some h := by
  unfold Pair.selection?
  cases x : readback? g pair.left <;> cases y : readback? g pair.right <;> simp
  rename_i a b
  cases a <;> cases b <;> decide

/-- Compare the auxiliary tetrahedral descriptors in the Blue Book Rule 5
table after Rule 4b ties. Equality preserves the chain reversal. -/
theorem selection_rule5 (pair : Pair) (g : Geometry) {l r : RS}
    (left : readback? g pair.left = some l) (right : readback? g pair.right = some r) :
    let descriptor := fun h : RS => (⟨.tetrahedralCenter,true,
      if h == .R then .senior else .junior⟩ : BlueBookP92.Rule5Descriptor)
    pair.selection? g = (BlueBookP92.rule5Decision? (descriptor l) (descriptor r)).map
      (fun o => if o == .eq then none else some (o == .gt)) := by
  cases l <;> cases r <;> simp only [Pair.selection?,left,right] <;> rfl

theorem selection_mirror (pair : Pair) (g : Geometry) :
    pair.selection? (mirror g) = (pair.selection? g).map (Option.map Bool.not) := by
  simp only [Pair.selection?,LocalizedGenericMarkedRecalculation.readback_mirror]
  cases readback? g pair.left <;> cases readback? g pair.right <;> try rfl
  rename_i a b
  cases a <;> cases b <;> rfl

end TetraStereo.Engine.RingPairedAxis

assert_kernel_only TetraStereo.Engine.RingPairedAxis.reroot_order
assert_kernel_only TetraStereo.Engine.RingPairedAxis.selection_exact
assert_kernel_only TetraStereo.Engine.RingPairedAxis.selection_mirror
assert_kernel_only TetraStereo.Engine.RingPairedAxis.far_hand
assert_kernel_only TetraStereo.Engine.RingPairedAxis.paired_rule4b
assert_kernel_only TetraStereo.Engine.RingPairedAxis.pair_realizes
assert_kernel_only TetraStereo.Engine.RingPairedAxis.selection_rule5
