import Rule1bDeuteratedConstruction
import OriginMetricSpiro
import TetraStereo.Engine.RingRootwardTieSearch
import TetraStereo.Engine.RingOutwardOriginDepth

namespace RootwardTieSites
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingCoreDirection RingDonorCentroid
open RingRootwardTieSearch (scan incoming)
open RingAuxiliaryClosureChoice (Metric keysAt?)
open private coreTree? source children component? from TetraStereo.Engine.RingAlkeneAuxiliary
open private input? from OriginMetricSpiro
open private tree from Rule1bDeuteratedConstruction
open RingOutwardOriginDepth (localDistance? firstMidpoint?)
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private def candidates (v : CanonicalSourceTree) :=
  (scan (nodes v) ⟨v,none⟩).map fun c =>
    ((source c.tree).history.reverse,incoming c,
     ((children c.tree).filter fun u => nodes u == incoming c).map fun u => (source u).atom)

private def siteSummary? (m : RawMolecule) (r : Nat) := do
  let v ← coreTree? m r []
  return (nodes v,candidates v)

/-- Compare the two outward oxygen arms in their real C-3/C-7 frames.
Check that the carbon leading back to C-0 is separated by Rule 1a from both. -/
private def outward? (m : RawMolecule) (v : CanonicalSourceTree) (path : List Nat)
    (parent left right : Nat) (metric : Metric) := do
  let c ← RingTwoSidedDonors.follow? path ⟨v,none⟩
  let keys ← keysAt? m 0 path metric v c
  let b ← keys.lookup parent
  let l ← keys.lookup left
  let r ← keys.lookup right
  let atomic := fun (x y : CanonicalBranchKey) => compareSparseCanonicalLayers compareCIPAtomicLabel x.rule1a y.rule1a
  guard (atomic b l != Ordering.eq && atomic b r != Ordering.eq && atomic l r == Ordering.eq)
  return (compareSparseCanonicalLayers compareRule1bRootDistance l.rule1b r.rule1b,
    ← compareCanonicalBranchKeys? l r)

theorem alcohol_sites : siteSummary? Rule1bDeuteratedConstruction.labeled 11 =
    some (138,[([11,10],22,[16,21]),([11,10,1],67,[2])]) := by
  rw [siteSummary?,tree]
  decide +kernel

/-- Atom and bond order of OriginMetricSpiro.mol. The replay checks this
literal against the existing file decoder. -/
private def spiro : RawMolecule where
  atoms := ([.C,.C,.O,.C,.O,.C,.O,.C,.O,.H,.H,.H,.H] : List Element).map AtomSpec.aliphatic
  bonds := ([(0,1),(0,2),(1,3),(2,3),(1,4),(3,4),(0,5),(0,6),(5,7),(6,7),(5,8),(7,8),
    (1,9),(3,10),(5,11),(7,12)] : List (Nat × Nat)).map (fun (a,b) => ⟨a,b,.single⟩)

theorem spiro_admitted : spiro.admissible? = true := by decide +kernel

theorem spiro_sites : siteSummary? spiro 0 = some (55,[]) := by decide +kernel

private def localPair? (m : RawMolecule) (v : CanonicalSourceTree) (path : List Nat) (l r : Nat) := do
  let c ← RingTwoSidedDonors.follow? path ⟨v,none⟩
  let arm : Nat → Option (CanonicalBranchKey × List Nat) := fun a => do
    let [u] := (children c.tree).filter (fun t => (source t).atom == a) | none
    let k ← component? m (localDistance? path.length) (fun _ _ _ => some none)
      (2*m.atomCount+3) 1 v u none
    let spheres := k.constitutional.sourceOccurrences.filterMap fun (entry : CanonicalSourceEntry) =>
      match entry.2.provenance with | .ringDuplicate d => some d | _ => none
    return (k.constitutional,spheres)
  let (x,ds) ← arm l
  let (y,es) ← arm r
  return (ds,es,firstMidpoint? (ds ++ es),← compareCanonicalBranchKeys? x y)

private abbrev Report := (Ordering × Ordering) × (Ordering × Ordering) ×
  (List Nat × List Nat × Option Nat × Ordering)

private def comparisons? (path : List Nat) (b l r : Nat) : Option Report := do
  let m := spiro
  let v ← coreTree? m 0 []
  return (← outward? m v path b l r .construction, ← outward? m v path b l r .auxiliary,
    ← localPair? m v path l r)

private def expectedOutward : Option Report → Bool
  | some ((.gt,.gt),(.lt,.lt),([0],[1],some 1,.lt)) => true
  | _ => false

theorem left_outward : expectedOutward (comparisons? [1,3] 1 2 4) = true := by decide +kernel
theorem right_outward : expectedOutward (comparisons? [5,7] 5 6 8) = true := by decide +kernel

#eval show IO Unit from do
  let some (m,_) := input? | throw (IO.userError "spiro input")
  unless m == spiro do throw (IO.userError "spiro graph literal differs from molfile")
  IO.println s!"alcohol {repr (siteSummary? Rule1bDeuteratedConstruction.labeled 11)}"
  IO.println s!"spiro {repr (siteSummary? m 0)}"
  for (path,b,l,r) in [([1,3],1,2,4),([5,7],5,6,8)] do
    let result := comparisons? path b l r
    unless expectedOutward result do throw (IO.userError "unexpected outward comparison")
    IO.println s!"{path} {repr result}"

end RootwardTieSites
assert_kernel_only RootwardTieSites.alcohol_sites
assert_kernel_only RootwardTieSites.spiro_admitted
assert_kernel_only RootwardTieSites.spiro_sites
assert_kernel_only RootwardTieSites.left_outward
assert_kernel_only RootwardTieSites.right_outward
