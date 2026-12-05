import TetraStereo.Engine.RingCyclicOxime
import TetraStereo.Engine.RingOximeClosureChoices

namespace TetraStereo.Engine.RingOximeLikePair
open OneCenter RawMolecule RingAlkeneAuxiliary RingMonoalkeneReport.Exocyclic
open LocalizedGenericMarkedRecalculation (Geometry readback? mirror readback_mirror)
open private withHand withHand_realized Realizes allHands allHands_realized from TetraStereo.Engine.RingOximeDonorTable
open private compile? from TetraStereo.Engine.RingCyclicOxime
open private trace? side? pairing? from TetraStereo.Engine.RingMonoalkeneReport
open private coreTree? saturatedArmKey? saturatedTreesIn? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- A like pair selects the first arm. On reflection both hands reverse. -/
def decision (a b : RS) : RingRetainedStereoDecision.Result := ⟨some .likePair,if a == b then 1 else -1⟩

def checked (depth : Nat) (p : ForkTrees) (main entry : List Nat) (rest : List (List Nat)) : Bool :=
  [RS.R,.S].all fun a => [RS.R,.S].all fun b => allHands (fun read =>
    RingAlkeneDonors.compareHands? depth p.left p.right read == some (decision a b)) rest
    (withHand entry b (withHand main a (fun _ => none)))

/-- The earlier rules tie and the native like-pair comparison has the same
signed result everywhere the table's rows have a nonzero determinant. -/
theorem comparison {depth p main entry rest} (pass : checked depth p main entry rest)
    (g : Geometry) {a b} (hm : readback? g main = some a) (he : readback? g entry = some b)
    (ready : ∀ r ∈ rest, (readback? g r).isSome) :
    RingAlkeneDonors.compareTrees? depth p.left p.right g = some (decision a b) := by
  have mem (h : RS) : h ∈ [RS.R,.S] := by cases h <;> simp
  have all := List.all_eq_true.mp (List.all_eq_true.mp pass a (mem a)) b (mem b)
  obtain ⟨f,ok,realized⟩ := allHands_realized all ready (withHand_realized
    (withHand_realized (old := fun _ _ h => by contradiction) hm) he)
  exact RingAlkeneDonors.compareHands_realized g realized (beq_iff_eq.mp ok)

theorem reflection {depth p main entry rest} (pass : checked depth p main entry rest)
    (g : Geometry) {a b} (hm : readback? g main = some a) (he : readback? g entry = some b)
    (ready : ∀ r ∈ rest, (readback? g r).isSome) :
    RingAlkeneDonors.compareTrees? depth p.left p.right (mirror g) = some (decision a b) := by
  have measured {row h} (hx : readback? g row = some h) : readback? (mirror g) row = some h.swap := by
    rw [readback_mirror,hx,Option.map_some]
  have x := comparison pass (mirror g) (measured hm) (measured he) (fun r hr => by
    simpa only [readback_mirror,Option.isSome_map] using ready r hr)
  cases a <;> cases b <;> exact x

structure Plan where
  main : List Nat
  entry : List Nat
  remaining : List (List Nat)

/- Collect physical tetrahedra from both occurrence trees. A sorted row
identifies all orderings of the same four physical ligands. -/
private def siteRows (dependent : Bool) : RingAlkeneDonors.Site → List (List Nat)
  | .absent => []
  | .fixed atoms => [atoms.mergeSort]
  | .dependent rays => if dependent then [(rays.map (·.atom)).mergeSort] else []

mutual
  private def treeRows (dependent : Bool) : RingAlkeneDonors.Tree → List (List Nat)
    | .node site kids => siteRows dependent site ++ forestRows dependent kids
  private def forestRows (dependent : Bool) : RingAlkeneDonors.Forest → List (List Nat)
    | .nil => []
    | .cons _ _ child rest => treeRows dependent child ++ forestRows dependent rest
end

private def support? (depth : Nat) (p : ForkTrees) (main near : List Nat) : Option (List (List Nat)) :=
  let rows (dependent : Bool) :=
    ((treeRows dependent p.left ++ treeRows dependent p.right).eraseDups).filter
      (fun r => r != main.mergeSort && r != near.mergeSort)
  let fixed := rows false
  if checked depth p main near fixed then some fixed
  else
    let all := rows true
    if all != fixed && checked depth p main near all then some all else none

private theorem support_checked {depth p main near rows}
    (accepted : support? depth p main near = some rows) : checked depth p main near rows := by
  unfold support? at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
    assumption
  · split at accepted
    · cases accepted
      exact (Bool.and_eq_true_iff.mp (by assumption)).2
    · contradiction

/-- Both saturated arms tie constitutionally and both imine-copy choices yield the same trees. -/
private def pair? (m : RawMolecule) (i n first second : Nat) : Option ForkTrees := do
  let left ← saturatedArmKey? m i first
  let right ← saturatedArmKey? m i second
  guard (compareCanonicalBranchKeys? left right == some .eq)
  let tree ← coreTree? m i [(i,n)]
  RingCoreCopies.projectionConsensus? [(i,n)] tree (saturatedTreesIn? m i first second)

private theorem pair_source {m i n first second p} (ok : pair? m i n first second = some p) :
    ∃ tree, coreTree? m i [(i,n)] = some tree ∧
      ∀ chosen, chosen.Sublist [(i,n)] → saturatedTreesIn? m i first second
        (RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins chosen) tree) = some p := by
  unfold pair? at ok
  iterate 3 obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tree,root,ok⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨tree,root,(RingCoreCopies.projectionConsensus_iff ..).mp ok⟩

/-- Trace the tether to its first non-methylene. Admission depends on
the two compiled trees and every independent hand in their selected support. -/
def plan? (m : RawMolecule) (i n : Nat) (f : RingFace) : Option Plan := do
  guard (m.atoms.all fun a => a.tetrahedral?.isNone)
  let (stem,entry) ← trace? m m.atomCount f.center f.alkyl
  let pair ← pair? m i n f.nearA f.nearB
  let (out,_) ← trace? m m.atomCount i f.nearA
  let path := out ++ [f.center]
  let main ← invariantDonorOrder? m i path [(i,n)]
  let near ← invariantDonorOrder? m i (path ++ stem ++ [entry]) [(i,n)]
  let rows ← support? (m.atomCount+2) pair main near
  return ⟨main,near,rows⟩

theorem plan_sound {m i n f v} (accepted : plan? m i n f = some v) :
    ∃ tree pair, coreTree? m i [(i,n)] = some tree ∧
      (∀ chosen, chosen.Sublist [(i,n)] → saturatedTreesIn? m i f.nearA f.nearB
        (RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins chosen) tree) = some pair) ∧
      checked (m.atomCount+2) pair v.main v.entry v.remaining = true := by
  unfold plan? at accepted
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨pair,compiled,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨tree,root,views⟩ := pair_source compiled
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  iterate 2 obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,pass,out⟩ := Option.bind_eq_some_iff.mp rest
  cases out
  exact ⟨_,_,root,views,support_checked pass⟩

/-- The result type includes both ordinary and enantiomorphic imine bonds. -/
structure Report where
  center : Nat
  bond : StereoOutcome
  atom : RS
  deriving DecidableEq, Repr

private def rows? (m : RawMolecule) (i n : Nat) (f : RingFace) := do
  let v ← plan? m i n f
  return v.main :: v.entry :: v.remaining

private def ordinary? (m : RawMolecule) (cfg : SpatialConfiguration) (i n : Nat) : Option Report := do
  let f ← compile? m i n rows?
  guard (cfg.positions.length == m.atomCount)
  let main :: entry :: remaining := f.requiredRows | none
  let g := fun j => cfg.positions[j]?
  let a ← RingDonorGeometry.stableHand? m g 0 main
  let b ← readback? g entry
  guard (remaining.all fun row => (readback? g row).isSome)
  let x ← side? g i n f.first f.oxygen
  let y ← side? g i n f.second f.oxygen
  let cis ← pairing? x (-x) y (-y)
  let atom ← RingDonorGeometry.stableHand? m g 0 (if cis then f.orders.besideFirst else f.orders.besideSecond)
  return ⟨f.center,.alkene (if (a == b) == cis then .Z else .E),atom⟩

/-- Use the rule and sign on both geometries. Rule 4b preserves the
senior arm on reflection, and Rule 5 exchanges it. -/
def measuredBond? (a b : RingRetainedStereoDecision.Result) (cis : Bool) : Option StereoOutcome := do
  guard (a.score != 0)
  let together := decide (0 < a.score) == cis
  match a.rule,b.rule with
  | some .likePair,some .likePair =>
    guard (a.score == b.score)
    return .alkene (if together then .Z else .E)
  | some .fixedPair,some .fixedPair =>
    guard (b.score == -a.score)
    return .enantiomorphicDoubleBond (if together then .seqCis else .seqTrans)
  | _,_ => none

theorem measuredBond_ordinary_iff (a b : RingRetainedStereoDecision.Result) (cis : Bool) (ez : DoubleBondStereo) :
    measuredBond? a b cis = some (.alkene ez) ↔
      a.score ≠ 0 ∧ a.rule = some .likePair ∧ b.rule = some .likePair ∧ a.score = b.score ∧
        (if decide (0 < a.score) == cis then .Z else .E) = ez := by
  rcases a with ⟨_ | r,x⟩ <;> rcases b with ⟨_ | s,y⟩
  all_goals try cases r
  all_goals try cases s
  all_goals by_cases hx : x = 0 <;> simp [measuredBond?,hx,Option.bind_eq_some_iff,guard]

theorem measuredBond_sequence_iff (a b : RingRetainedStereoDecision.Result) (cis : Bool)
    (label : SequenceDoubleBondDescriptor) :
    measuredBond? a b cis = some (.enantiomorphicDoubleBond label) ↔
      a.score ≠ 0 ∧ a.rule = some .fixedPair ∧ b.rule = some .fixedPair ∧ b.score = -a.score ∧
        (if decide (0 < a.score) == cis then .seqCis else .seqTrans) = label := by
  rcases a with ⟨_ | r,x⟩ <;> rcases b with ⟨_ | s,y⟩
  all_goals try cases r
  all_goals try cases s
  all_goals by_cases hx : x = 0 <;> simp [measuredBond?,hx,Option.bind_eq_some_iff,guard]

/-- An unresolved closure order can be bypassed when *every* independent
combination of the two local metrics has the same full signed decision. -/
def readings? (m : RawMolecule) (i n first second : Nat) (g : Geometry) :
    Option RingOximeClosureChoices.Reading := do
  if let some p := pair? m i n first second then
    let compareAt := RingAlkeneDonors.compareTrees? (m.atomCount+2) p.left p.right
    return (← compareAt g, ← compareAt (mirror g))
  RingOximeClosureChoices.raw? m i n first second g

/-- The configuration of a pendant with dependent stereocentres can change
the deciding rule. Read both full trees on the supplied geometry and its mirror. -/
def measured? (m : RawMolecule) (cfg : SpatialConfiguration) (i n : Nat) : Option Report := do
  guard (cfg.positions.length == m.atomCount && m.atoms.all fun a => a.tetrahedral?.isNone)
  let f ← compile? m i n (fun _ _ _ _ => some [])
  let g := fun j => cfg.positions[j]?
  let (a,b) ← readings? m i n f.first f.second g
  let x ← side? g i n f.first f.oxygen
  let y ← side? g i n f.second f.oxygen
  let cis ← pairing? x (-x) y (-y)
  let bond ← measuredBond? a b cis
  let atom ← RingDonorGeometry.stableHand? m g 0 (if cis then f.orders.besideFirst else f.orders.besideSecond)
  return ⟨f.center,bond,atom⟩

private def extended? (m : RawMolecule) (cfg : SpatialConfiguration) (i n : Nat) : Option Report := do
  if let some r := ordinary? m cfg i n then return r
  measured? m cfg i n

def fromRaw? (m : RawMolecule) (cfg : SpatialConfiguration) (i j : Nat) : Option Report := do
  if let some f := RingCyclicOxime.frame? m i j then
    let r ← f.read? m cfg
    return ⟨r.center,.enantiomorphicDoubleBond r.bond,r.atom⟩
  if m.atomZAt i == 7 then extended? m cfg j i else extended? m cfg i j

end TetraStereo.Engine.RingOximeLikePair
assert_kernel_only TetraStereo.Engine.RingOximeLikePair.comparison
assert_kernel_only TetraStereo.Engine.RingOximeLikePair.reflection
assert_kernel_only TetraStereo.Engine.RingOximeLikePair.plan_sound
assert_kernel_only TetraStereo.Engine.RingOximeLikePair.fromRaw?
assert_kernel_only TetraStereo.Engine.RingOximeLikePair.measuredBond_ordinary_iff
assert_kernel_only TetraStereo.Engine.RingOximeLikePair.measuredBond_sequence_iff
