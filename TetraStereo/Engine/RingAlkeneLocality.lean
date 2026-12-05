import TetraStereo.Engine.RingAlkeneConfiguration

/-! Detachment locality for the two exterior ligands at one end of a
cyclic alkene. This is an explicit hypothesis about the stereogenic core. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingAlkeneLocality
open OneCenter RingAlkeneConfiguration

inductive Convention where
  | independent
  | wholeBond
  | firstRoot
  | secondRoot
  | suppressPi
  deriving Repr, DecidableEq

structure Site where
  mol : RawMolecule
  near : Nat
  far : Nat
  ring : Nat
  pendant : Nat

def Site.Admitted (s : Site) : Prop :=
  supported s.mol = true ∧ ∃ f, (frame? s.mol s.near s.far).map Subtype.val = some f ∧
    f.leftRing = s.ring ∧ f.leftOther = s.pendant

abbrev Layers := List (List RawMolecule.CanonicalAtomicEntry)

private def leaf (z : Nat) : Layers := [[([],⟨z,1⟩)]]

private def assemble (z : Nat) (children : List Layers) : Layers :=
  let sorted := sortDescBy (fun a b =>
    RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel a b != .lt) children
  let height := sorted.foldl (fun depth k => max depth k.length) 0
  leaf z ++ (List.range height).map fun d => sorted.zipIdx.flatMap fun (k,slot) =>
    RawMolecule.prefixCanonicalAtomicLayer slot (k.getD d [])

/-- Rank nuclear charges on a finite prefix, preserving sibling positions.
Mancude fractional labels require a different observation. -/
def atomicLayers (m : RawMolecule) : Nat → RingEndocyclicCoreCut.Tree → Layers
  | 0,.node v _ => leaf (m.atomZAt v)
  | d+1,.node v children => assemble (m.atomZAt v) (children.map (atomicLayers m d))

/-- Compare edge walks from the two attachments. A closure on the final
sphere contributes its atom label. An interior revisit makes this comparison
unavailable. Depth zero observes the attachment atom alone (sphere I). -/
def beforeReturnComparison? (s : Site) (d : Nat) : Option Ordering := do
  let root := RawMolecule.canonicalRoot s.near
  let r := root s.ring
  let p := root s.pendant
  guard (RingEndocyclicCoreCut.noInteriorReturn s.mol d r &&
    RingEndocyclicCoreCut.noInteriorReturn s.mol d p)
  let layers := fun n => atomicLayers s.mol d (RingEndocyclicCoreCut.walkTree s.mol d n)
  return RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel (layers r) (layers p)

/-- The independently unrolled comparison equals the same atomic-number
observation on the production occurrence trees at this depth. -/
theorem beforeReturnComparison_eq (s : Site) (d : Nat)
    (r : RingEndocyclicCoreCut.noInteriorReturn s.mol d (RawMolecule.canonicalRoot s.near s.ring) = true)
    (p : RingEndocyclicCoreCut.noInteriorReturn s.mol d (RawMolecule.canonicalRoot s.near s.pendant) = true) :
    let layers := fun a => atomicLayers s.mol d (RingEndocyclicCoreCut.tree s.mol (fun _ => false)
      d (RawMolecule.canonicalRoot s.near a))
    beforeReturnComparison? s d = some (RawMolecule.compareSparseCanonicalLayers
      RawMolecule.compareCIPAtomicLabel (layers s.ring) (layers s.pendant)) := by
  simp [beforeReturnComparison?,r,p,RingEndocyclicCoreCut.before_interior_return _ _ _ r,
    RingEndocyclicCoreCut.before_interior_return _ _ _ p]

/-- Only a strict comparison decides a priority. -/
def beforeReturnOrder? (s : Site) (d : Nat) : Option Ordering := do
  let o ← beforeReturnComparison? s d
  guard (o != .eq)
  return o

/-- Expand each real exterior atom along its own path. Every return to an
ancestor or to the core terminates at a copy. An edge of order k contributes
k−1 additional terminal copies even when its real parent is omitted. -/
def detachedFrom? (s : Site) : Nat → List Nat → Nat → Nat → Option Layers
  | 0, _, _, _ => none
  | fuel+1, seen, prev, v => do
    let z := s.mol.atomZAt v
    if v == s.near || v == s.far || seen.contains v then return leaf z
    let children ← (s.mol.writtenNeighbors v).mapM fun w => do
      let extra := List.replicate (s.mol.bondOrder v w - 1) (leaf (s.mol.atomZAt w))
      if w == prev then return extra
      return (← detachedFrom? s fuel (v::seen) v w) :: extra
    return assemble z children.flatten

def detachedArm? (s : Site) (fuel prev v : Nat) : Option Layers :=
  detachedFrom? s fuel [prev] prev v

def detached? (s : Site) : Option (Layers × Layers) := do
  let arm := detachedArm? s (s.mol.atomCount+1) s.near
  return (← arm s.ring, ← arm s.pendant)

/-- Identical written chemistry in a region extending from a physical ligand
up to its terminal core copies. The exterior vertices retain their neighbor
lists and bond orders. At a core atom only its atomic number is observed. -/
structure FragmentAgreement (s t : Site) (region : Nat → Prop) : Prop where
  near : s.near = t.near
  far : s.far = t.far
  label : ∀ v, region v → s.mol.atomZAt v = t.mol.atomZAt v
  exterior : ∀ v, region v → v ≠ s.near → v ≠ s.far →
    s.mol.writtenNeighbors v = t.mol.writtenNeighbors v ∧
    ∀ w ∈ s.mol.writtenNeighbors v, region w ∧ s.mol.bondOrder v w = t.mol.bondOrder v w

private theorem preserve_children {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, ∀ z, f x = some z → g x = some z) :
    ∀ zs, xs.mapM f = some zs → xs.mapM g = some zs := by
  induction xs with
  | nil => intro zs got; exact got
  | cons x xs ih =>
    intro zs got
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at got ⊢
    obtain ⟨a,ha,as,hs,eq⟩ := got
    exact ⟨a,h x (by simp) a ha,as,ih (fun w hw => h w (by simp [hw])) as hs,eq⟩

/-- Finite propagation theorem for arbitrarily many remote changes. A
successful fragment is reproduced at any greater traversal depth if the
atomic numbers and exterior adjacency agree up to the core. -/
private theorem visited_fragment_preserved {s t : Site} {region : Nat → Prop} (agree : FragmentAgreement s t region)
    (fuel extra : Nat) (seen : List Nat) (prev v : Nat) (inside : region v) (layers : Layers)
    (got : detachedFrom? s fuel seen prev v = some layers) :
    detachedFrom? t (fuel+extra) seen prev v = some layers := by
  induction fuel generalizing seen prev v layers with
  | zero => simp [detachedFrom?] at got
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [detachedFrom?, ← agree.near, ← agree.far, ← agree.label v inside] at got ⊢
    by_cases hn : v = s.near
    · simpa [hn] using got
    by_cases hf : v = s.far
    · simpa [hf] using got
    by_cases repeated : v ∈ seen
    · simpa [hn,hf,repeated] using got
    simp [hn, hf, repeated, Option.bind_eq_some_iff] at got ⊢
    have adj := agree.exterior v inside hn hf
    rw [← adj.1]
    obtain ⟨cs,hcs,result⟩ := got
    refine ⟨cs,preserve_children _ _ _ ?_ cs hcs,result⟩
    intro w hw zs old
    obtain ⟨mem,order⟩ := adj.2 w hw
    rw [← order, ← agree.label w mem]
    by_cases parent : w = prev
    · simpa [parent] using old
    simp [parent, Option.bind_eq_some_iff] at old ⊢
    obtain ⟨sub,ok,endEq⟩ := old
    exact ⟨sub,ih _ _ _ mem _ ok,endEq⟩

theorem fragment_preserved {s t : Site} {region : Nat → Prop} (agree : FragmentAgreement s t region)
    (fuel extra prev v : Nat) (inside : region v) (layers : Layers)
    (got : detachedArm? s fuel prev v = some layers) :
    detachedArm? t (fuel+extra) prev v = some layers :=
  visited_fragment_preserved agree fuel extra [prev] prev v inside layers got

/-- An arbitrary extension of the molecule can alter anything beyond the
two core atoms. If it preserves both near-end exterior components, their
*entire* computed keys are preserved, including when new atoms are added. -/
theorem detached_preserved {s t : Site} {region : Nat → Prop} (agree : FragmentAgreement s t region)
    (ring : s.ring = t.ring) (pendant : s.pendant = t.pendant)
    (hr : region s.ring) (hp : region s.pendant) (size : s.mol.atomCount ≤ t.mol.atomCount)
    (pair : Layers × Layers) (got : detached? s = some pair) : detached? t = some pair := by
  simp only [detached?,Option.bind_eq_bind,Option.bind_eq_some_iff] at got ⊢
  obtain ⟨a,ha,b,hb,eq⟩ := got
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le size
  rw [hd,show s.mol.atomCount + d + 1 = (s.mol.atomCount+1) + d by omega,
    ← agree.near, ← ring, ← pendant]
  exact ⟨a,fragment_preserved agree _ _ _ _ hr _ ha,b,fragment_preserved agree _ _ _ _ hp _ hb,eq⟩

/-- Complete sphere-major constitutional observations of the ring arm and
pendant arm in fixed physical order. Atom labels and sibling slots survive
projection. Atom numbering and duplicate provenance do not enter Rule 1a. -/
def observations? (s : Site) (whole suppress : Bool) : Option (Layers × Layers) := do
  let m := if suppress then withoutAxisPi s.mol s.near s.far else s.mol
  let h := if whole then [s.far,s.near] else [s.near]
  let ring ← RingEndocyclicClosure.armKey? m h s.ring
  let pendant ← RingEndocyclicClosure.armKey? m h s.pendant
  return (ring.rule1a,pendant.rule1a)

def order? (c : Convention) (atFirst : Bool) (s : Site) : Option Ordering :=
  let pair := match c with
    | .wholeBond => detached? s
    | .firstRoot => observations? s (!atFirst) false
    | .secondRoot => observations? s atFirst false
    | .suppressPi => observations? s false true
    | .independent => observations? s false false
  pair.map fun (x,y) => RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel x y

/-- Compare all sphere positions on each physical arm of the independently
detached fragment with the two production histories entered from the partner. -/
def sameObservations (x y : Layers) : Bool :=
  RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel x y == .eq

/-- Mancude hydrocarbon labels may store 12/2 where the explicit fragment
stores 6/1. The certificate compares exact rational observations and every
sibling position at every sphere in each of the two arms. -/
def checkedDetachment? (s : Site) : Option {pair : Layers × Layers //
    detached? s = some pair ∧ ∃ raw, observations? s true false = some raw ∧
      sameObservations pair.1 raw.1 = true ∧ sameObservations pair.2 raw.2 = true} := do
  let ⟨pair,hd⟩ ← (detached? s).attach
  let ⟨raw,hr⟩ ← (observations? s true false).attach
  if h : sameObservations pair.1 raw.1 = true ∧ sameObservations pair.2 raw.2 = true then
    return ⟨pair,hd,raw,hr,h⟩
  none

private def ringSenior? (s : Site) : Option Bool := do
  let pair := (← checkedDetachment? s).val
  match RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel pair.1 pair.2 with
  | .gt => return true
  | .lt => return false
  | .eq => none

/-- In a connected polycycle the selected bond is endocyclic exactly when
its ends remain connected after deleting it. Either exterior ligand can be
the first geometric reference, provided its ranking uses the same order. -/
private def polycyclicReferences? (m : RawMolecule) (p q : Nat) : Option (Nat × Nat × Nat × Nat) := do
  guard (m.bondOrder p q == 2)
  let edges := m.bonds.map fun b => (b.source,b.target)
  let reached := RawMolecule.reachableWithoutEdge (p,q) m.atomCount edges [p] [p]
  guard ((List.range m.atomCount).all reached.contains)
  let [a,b] := (m.writtenNeighbors p).erase q | none
  let [x,y] := (m.writtenNeighbors q).erase p | none
  return (a,b,x,y)

/-- Conditional whole-bond E/Z from two independently constructed fragment
pairs, each checked against the partner-entered production keys. The polycyclic
case uses the two written exterior neighbours as geometric references. -/
def detachedBond? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option AlkeneEZ := do
  guard (supported m && g.positions.length == m.atomCount)
  let p := min i j
  let q := max i j
  let (a,b,x,y) ← if m.bonds.length > m.atomCount then polycyclicReferences? m p q
    else (frame? m p q).map fun ⟨f,_⟩ => (f.leftRing,f.leftOther,f.rightRing,f.rightOther)
  let cis ← RingMonoalkeneReport.Exocyclic.cisArm? (fun v => g.positions[v]?) p q a b x y
  let l ← ringSenior? ⟨m,p,q,a,b⟩
  let r ← ringSenior? ⟨m,q,p,x,y⟩
  return RingEndocyclicClosure.descriptor cis l r

theorem detachedBond_swap (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    detachedBond? m g i j = detachedBond? m g j i := by
  unfold detachedBond?
  rw [Nat.min_comm i j, Nat.max_comm i j]

/-- If severing the other attachment to the C=C leaves both complete ligand
observations intact, changing remote chemistry must leave their order intact.
Quantifying over both possible focus orders excludes a serialization choice. -/
def DetachmentLocal (c : Convention) : Prop :=
  ∀ (s t : Site), s.Admitted → t.Admitted → (detached? s).isSome = true →
    detached? s = detached? t →
    ∀ first : Bool, order? c first s = order? c first t

theorem whole_local : DetachmentLocal .wholeBond := by
  intro s t _ _ _ same first
  simp only [order?,same]

/-- A graph-level locality condition. The antecedent inspects only the
unchanged exterior atoms and bonds and feasibility of the original traversal.
It does not compare either resulting ligand key. -/
def RemoteStable (c : Convention) : Prop :=
  ∀ (s t : Site) (region : Nat → Prop), s.Admitted → t.Admitted →
    FragmentAgreement s t region → s.ring = t.ring → s.pendant = t.pendant →
    region s.ring → region s.pendant → s.mol.atomCount ≤ t.mol.atomCount →
    (detached? s).isSome = true → ∀ first : Bool, order? c first s = order? c first t

theorem remoteStable_of_local {c : Convention} (localRule : DetachmentLocal c) : RemoteStable c := by
  intro s t region hs ht agree r p hr hp size formed first
  apply localRule s t hs ht formed _ first
  cases got : detached? s with
  | none => simp [got] at formed
  | some pair => exact (detached_preserved agree r p hr hp size pair got).symm

/-- Two real interventions suffice. One distinguishes independent starts
from cutting both attachments. The other distinguishes retaining the opposite
carbon while suppressing the double-bond copy from cutting both attachments. -/
theorem unique_of_interventions (s t u v : Site)
    (hs : s.Admitted) (ht : t.Admitted) (hu : u.Admitted) (hv : v.Admitted)
    (os : (detached? s).isSome = true)
    (ou : (detached? u).isSome = true)
    (same₁ : detached? s = detached? t)
    (same₂ : detached? u = detached? v)
    (fresh : order? .independent true s ≠ order? .independent true t)
    (pi : order? .suppressPi true u ≠ order? .suppressPi true v) (c : Convention) :
    DetachmentLocal c ↔ c = .wholeBond := by
  constructor
  · intro localRule
    cases c with
    | independent => exact (fresh (localRule s t hs ht os same₁ true)).elim
    | firstRoot => exact (fresh (localRule s t hs ht os same₁ true)).elim
    | secondRoot => exact (fresh (localRule s t hs ht os same₁ false)).elim
    | suppressPi => exact (pi (localRule u v hu hv ou same₂ true)).elim
    | wholeBond => rfl
  · rintro rfl
    exact whole_local

end TetraStereo.Engine.RingAlkeneLocality
assert_kernel_only TetraStereo.Engine.RingAlkeneLocality.unique_of_interventions
assert_kernel_only TetraStereo.Engine.RingAlkeneLocality.detachedBond_swap
assert_kernel_only TetraStereo.Engine.RingAlkeneLocality.detached_preserved
assert_kernel_only TetraStereo.Engine.RingAlkeneLocality.remoteStable_of_local
assert_kernel_only TetraStereo.Engine.RingAlkeneLocality.beforeReturnComparison_eq
