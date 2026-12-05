import TetraStereo.Engine.RingMixedLigandOrder
import OutwardEtherReturn

namespace MixedPrecedenceFork
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAuxiliaryClosureChoice
open RingMixedLigandOrder (certified under native)
open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private compare? from TetraStereo.Engine.RingAuxiliaryClosureChoice
open private ether from OutwardEtherReturn
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- An all-explicit charged graph. Along 0–1–2–3 the two outward carbon
arms return first to different nitrogen atoms. The left oxygen is a ring
copy, and the right oxygen is a terminal alkoxide. -/
private def fork : RawMolecule where
  atoms := ([.O,.N,.N,.C,.C,.C,.C,.C] : List Element).map AtomSpec.aliphatic ++
    [{element := .O,charge := -1}] ++ List.replicate 7 (AtomSpec.aliphatic .H)
  bonds := ([(0,1),(1,2),(2,3),(3,4),(3,5),(4,1),(5,2),(4,6),(5,7),(6,0),(7,8),
    (3,9),(4,10),(5,11),(6,12),(6,13),(7,14),(7,15)] : List (Nat × Nat)).map fun (a,b) => ⟨a,b,.single⟩

private def old? (metric : Metric) := do
  let v ← coreTree? fork 0 []
  let c ← RingTwoSidedDonors.follow? [1,2,3] ⟨v,none⟩
  let ks ← keysAt? fork 0 [1,2,3] metric v c
  let l ← ks.lookup 4
  let r ← ks.lookup 5
  guard (compareSparseCanonicalLayers compareCIPAtomicLabel l.rule1a r.rule1a == Ordering.eq)
  let cell := fun (k : CanonicalBranchKey) (row atom : Nat) => do
    let ns ← k.sourceNodes[row]?
    let ds ← k.rule1b[row]?
    let [(addr,n)] := ns.filter (fun (e : CanonicalSourceEntry) => e.2.atom == atom) | none
    return (addr,n.provenance,← ds.lookup addr)
  let (addrL,.ringDuplicate 1,dL) ← cell l 1 1 | none
  let (addrR,.ringDuplicate 2,dR) ← cell r 1 2 | none
  let (endL,.ringDuplicate 0,_) ← cell l 2 0 | none
  let (endR,.realAtom,_) ← cell r 2 8 | none
  guard (addrL == addrR && endL == endR)
  let expected := if metric == Metric.construction then (1,2) else (2,1)
  guard ((dL,dR) == expected)
  let cmp := compareSparseCanonicalLayers compareRule1bRootDistance
  guard (cmp (l.rule1b.take 1) (r.rule1b.take 1) == Ordering.eq &&
    cmp (l.rule1b.take 2) (r.rule1b.take 2) == compareRule1bRootDistance dL dR)
  return (compare? l r,compareCanonicalBranchKeys? l r)

/-- The four ligand coordinates define a local frame at carbon 3. -/
private def geometry : SpatialConfiguration :=
  ⟨[⟨3,-1,0⟩,⟨2,0,0⟩,⟨1,1,1⟩,⟨0,0,0⟩,⟨1,-1,-1⟩,⟨-1,1,-1⟩,⟨2,-2,-1⟩,⟨-2,1,-2⟩,
    ⟨-3,2,-2⟩,⟨-1,-1,1⟩,⟨1,-1,-2⟩,⟨-1,2,-1⟩,⟨2,-3,-1⟩,⟨2,-2,-2⟩,⟨-2,0,-2⟩,⟨-2,1,-3⟩]⟩

private def forkResult (m : Metric) := (old? m,certified fork 0 [1,2,3] m 4 5,
  RingMixedLigandOrder.ranks? fork 0 [1,2,3] m,RingMixedLigandOrder.hand? fork geometry 0 [1,2,3] m)

private def forkMatches (metric : Metric) (o : Ordering) (ids : List Nat) (h : RS) : Bool :=
  forkResult metric == (some (none,some o),some o,some ids,some h)

theorem construction_fork : certified fork 0 [1,2,3] .construction 4 5 = some .gt := by decide +kernel
theorem focused_fork : certified fork 0 [1,2,3] .auxiliary 4 5 = some .lt := by decide +kernel

theorem fork_all (p : RingMixedPrecedence.Policy) :
    under p fork 0 [1,2,3] .construction 4 5 = some .gt ∧
    under p fork 0 [1,2,3] .auxiliary 4 5 = some .lt :=
  ⟨RingMixedLigandOrder.all_policies construction_fork p,RingMixedLigandOrder.all_policies focused_fork p⟩

#eval show IO Unit from do
  unless forkMatches .construction .gt [2,4,5,9] .S && forkMatches .auxiliary .lt [2,5,4,9] .R do
    throw (IO.userError "unexpected deciding sphere, full order or local hand")
  IO.println s!"construction {repr (forkResult .construction)}"
  IO.println s!"focused {repr (forkResult .auxiliary)}"

private def fresh (m : Metric) :=
  (RingMixedLigandOrder.ranks? fork 3 [] m,RingMixedLigandOrder.hand? fork geometry 3 [] m)

#eval show IO Unit from do
  let expected := (some [2,4,5,9], some RS.S)
  unless fresh .construction == expected && fresh .auxiliary == expected do
    throw (IO.userError "unexpected freshly rooted rank or hand")
  IO.println s!"fresh C-3, both metrics {repr expected}"

private def etherResult (f : Nat) := Id.run do
  let path := (List.range f).map (·+1)
  let test := fun p => under p (ether f) 0 path .auxiliary (f+1) (f+2)
  return (certified (ether f) 0 path .auxiliary (f+1) (f+2),
    test RingMixedPrecedence.copyFirst,test RingMixedPrecedence.realFirst)

private def refused (f : Nat) : Bool :=
  etherResult f == (none,some Ordering.gt,some Ordering.lt)

theorem ether_controls : [1,2,3,6].all refused = true := by decide +kernel
#eval [1,2,3,6].map fun f => (f,etherResult f)

end MixedPrecedenceFork
assert_kernel_only MixedPrecedenceFork.ether_controls
assert_kernel_only MixedPrecedenceFork.construction_fork
assert_kernel_only MixedPrecedenceFork.focused_fork
assert_kernel_only MixedPrecedenceFork.fork_all
