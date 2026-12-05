import TetraStereo.Engine.RingOximeDonorTable

/-! Two individual configurations in an even cycloalkanone oxime with an
opposite CH bearing an alkyl or cycloalkyl substituent. Each ranking is obtained in its own rooted digraph. -/
namespace TetraStereo.Engine.RingCyclicOxime
open OneCenter RawMolecule RingMonoalkeneReport.Exocyclic RingAlkeneAuxiliary
open private faceSkeleton? trace? alkylShape? side? pairing? from TetraStereo.Engine.RingMonoalkeneReport

structure Report where
  center : Nat
  bond : SequenceDoubleBondDescriptor
  atom : RS
  deriving DecidableEq, Repr

/-- Rule 5 acts on the two occurrences of the shared CH. -/
def bondLabel? (first second : RS) (cis : Bool) : Option SequenceDoubleBondDescriptor := do
  guard (first != second)
  return if (first == .R) == cis then .seqCis else .seqTrans

theorem bondLabel_equiv (a b : RS) (cis : Bool) :
    bondLabel? b a (!cis) = bondLabel? a b cis := by
  cases a <;> cases b <;> cases cis <;> rfl

private def atomOrder? (m : RawMolecule) (f : RingFace) (firstWins : Bool) : Option (List Nat) := do
  let keyed ← (m.writtenNeighbors f.center).mapM fun a => do
    return (a,← RingMonoalkeneReport.key? m f.center a)
  let before := fun (a b : Nat × CanonicalBranchKey) =>
    match compareCanonicalBranchKeys a.2 b.2 with
    | .gt => true
    | .lt => false
    | .eq => if firstWins then a.1 == f.armA && b.1 == f.armB else a.1 == f.armB && b.1 == f.armA
  let ranked ← keyed.permutations'.find? fun row => decide (row.Pairwise (fun x y => before x y = true))
  return ranked.map Prod.fst

/-- The two real branches tie in Rules 1a, 1b and 2. On this skeleton
the ring paths contain no stereo-bearing group before the shared CH. -/
private def tied? (m : RawMolecule) (p a b : Nat) : Bool := Id.run do
  let some x := RingMonoalkeneReport.key? m p a | return false
  let some y := RingMonoalkeneReport.key? m p b | return false
  return compareCanonicalBranchKeys x y == .eq

/-- Geometry-independent orders of the same four physical donor rays. The
last two orders assume that oxygen lies beside the first or second imine arm. -/
structure Orders where
  firstAux : List Nat
  secondAux : List Nat
  besideFirst : List Nat
  besideSecond : List Nat
  deriving DecidableEq, Repr

structure Frame where
  carbon : Nat
  nitrogen : Nat
  oxygen : Nat
  first : Nat
  second : Nat
  center : Nat
  orders : Orders
  requiredRows : List (List Nat) := []

def Orders.assign? (orders : Orders) (m : RawMolecule)
    (g : LocalizedGenericMarkedRecalculation.Geometry) (cis : Bool) : Option (SequenceDoubleBondDescriptor × RS) := do
  let hand := RingDonorGeometry.stableHand? m g 0
  let bond ← bondLabel? (← hand orders.firstAux) (← hand orders.secondAux) cis
  return (bond,← hand (if cis then orders.besideFirst else orders.besideSecond))

private def requiredRows? (m : RawMolecule) (p n : Nat) (f : RingFace) : Option (List (List Nat)) :=
  if (alkylShape? m m.atomCount [f.center] f.center f.alkyl).isSome ||
      (RingCycloalkylPendant.check? m f.center f.alkyl).isSome then some []
  else RingOximeDonorTable.requiredRows? m p n f

/-- Use both root digraphs. At C=N, rank the two occurrences of the donor.
At the CH, rank the two occurrences of C=N by their cis/trans auxiliaries. -/
private def compile? (m : RawMolecule) (p n : Nat)
    (admission : RawMolecule → Nat → Nat → RingFace → Option (List (List Nat)) := requiredRows?) : Option Frame := do
  guard (m.atomZAt p == 6 && m.atomZAt n == 7 && m.bondOrder p n == 2 &&
    m.valenceOK? && m.stereochemicalAdmissible?)
  guard (m.atoms.zipIdx.all fun (a,i) => a.charge == 0 && !a.aromatic && a.isotope?.isNone &&
    a.explicitHydrogens == 0 && m.implicitHydrogensAt? i == some 0 &&
    (a.element == .C || a.element == .H || a.element == .O || a.element == .N))
  guard (m.bonds.all fun e => e.kind == .single || (e.kind == .double &&
    ((e.source == p && e.target == n) || (e.source == n && e.target == p))))
  let [o] := (m.writtenNeighbors n).erase p | none
  guard (m.atomZAt o == 8 && (m.atoms.countP (·.element == .N)) == 1 && (m.atoms.countP (·.element == .O)) == 1)
  let [oh] := (m.writtenNeighbors o).erase n | none
  guard (m.atomZAt oh == 1)
  let (f,_) ← faceSkeleton? m p n
  let requiredRows ← admission m p n f
  guard (tied? m p f.nearA f.nearB && tied? m f.center f.armA f.armB)
  let (a,_) ← trace? m m.atomCount p f.nearA
  let (b,_) ← trace? m m.atomCount p f.nearB
  let aux (path : List Nat) := invariantDonorOrder? m p (path ++ [f.center]) [(p,n)]
  let closer (path : List Nat) := do
    let win ← coreRayComparison? m f.center (path.reverse ++ [p]) f.nearA f.nearB [] []
    guard (win != .eq)
    return win == .gt
  let first ← closer a
  let second ← closer b
  guard (first != second)
  return ⟨p,n,o,f.nearA,f.nearB,f.center,
    ⟨← aux a,← aux b,← atomOrder? m f first,← atomOrder? m f (!first)⟩,requiredRows⟩

def frame? (m : RawMolecule) (i j : Nat) : Option Frame :=
  if m.atomZAt i == 7 then compile? m j i else compile? m i j

/-- For each OH face, true predicts that seqCis accompanies R. -/
structure Coupling where
  besideFirst : Bool
  besideSecond : Bool
  deriving Repr, DecidableEq

def coupling? (o : Orders) : Option Coupling := do
  let p := RawMolecule.permutationIsEven o.firstAux
  guard (p != RawMolecule.permutationIsEven o.secondAux)
  return ⟨p == RawMolecule.permutationIsEven o.besideFirst, p != RawMolecule.permutationIsEven o.besideSecond⟩

def rawCoupling? (m : RawMolecule) (i j : Nat) : Option Coupling :=
  (frame? m i j).bind fun f => coupling? f.orders

def Frame.read? (f : Frame) (m : RawMolecule) (cfg : SpatialConfiguration) : Option Report := do
  let g := fun i => cfg.positions[i]?
  guard (cfg.positions.length == m.atomCount && f.requiredRows.all fun row =>
    (LocalizedGenericMarkedRecalculation.readback? g row).isSome)
  let side := side? g f.carbon f.nitrogen
  let x ← side f.first f.oxygen
  let y ← side f.second f.oxygen
  let cis ← pairing? x (-x) y (-y)
  let (bond,atom) ← f.orders.assign? m g cis
  return ⟨f.center,bond,atom⟩

/-- Fully written, neutral hydroxyimine with equal methylene paths to an
opposite CH and an admitted saturated pendant. An antipodally methyl-substituted pendant requires both raw donor trees to
select the main donor by Rule 5 throughout the full local hand table. -/
def fromRaw? (m : RawMolecule) (cfg : SpatialConfiguration) (i j : Nat) :=
  (frame? m i j).bind (fun f => f.read? m cfg)

end TetraStereo.Engine.RingCyclicOxime
assert_kernel_only TetraStereo.Engine.RingCyclicOxime.bondLabel_equiv
