import TetraStereo.Engine.RingAlkeneAuxiliary

/-! Higher-order copy-policy effects on explicit cyclic cumulene graphs.
The fixture includes the bracket H0 declarations of neutral divalent carbons. -/
namespace CumuleneInteriorInteractions
open TetraStereo.OneCenter TetraStereo.Engine
open BlueBookP91 (Descriptor)

private structure Sample where
  name : String
  atoms : List String
  charges : List Int
  zeroH : List Nat
  bonds : List (List Nat)
  points : List (List Int)
  base : String
  full : String
  deriving Lean.FromJson, Lean.ToExpr

private def rows : Except String (List Sample) :=
  ((include_str "random-rings/alkene-auxiliaries/interior-interactions.jsonl").splitOn "\n").filter
    (· != "") |>.mapM (fun s => Lean.Json.parse s >>= Lean.fromJson?)

private def molecule (s : Sample) : RawMolecule := {
  atoms := (s.atoms.zip s.charges).zipIdx.map fun ((z,c),i) =>
    {AtomSpec.aliphatic (if z == "H" then .H else .C) with
      charge := c
      explicitHydrogens? := if s.zeroH.contains i then some 0 else none}
  bonds := s.bonds.map fun b => ⟨b[0]!, b[1]!, if b[2]! == 2 then .double else .single⟩ }

private def geometry (s : Sample) (mirror : Bool) : SpatialConfiguration :=
  ⟨s.points.map fun p =>
    let pt : CartesianPoint3 := ⟨(p[0]! : Int), (p[1]! : Int), (p[2]! : Int)⟩
    if mirror then pt.reflectX else pt⟩

private def letter (s : String) (mirror : Bool) : Option Descriptor := match s with
  | "E" => some .capitalE | "Z" => some .capitalZ
  | "seqTrans" => some (if mirror then .seqCis else .seqTrans)
  | "seqCis" => some (if mirror then .seqTrans else .seqCis)
  | "P" => some (if mirror then .capitalM else .capitalP)
  | "M" => some (if mirror then .capitalP else .capitalM)
  | "p" => some .lowercaseP | "m" => some .lowercaseM
  | _ => none


elab "interactionSample%" name:str : term => do
  let .ok samples := rows | throwError "invalid interaction table"
  let [s] := samples.filter (fun s => s.name == name.getString) | throwError "expected one sample"
  return Lean.toExpr s

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
private def pair := interactionSample% "pair"

/-- Both singly altered policies leave the axis-return ray senior at donor 6.
Only the simultaneous suppression of both interior duplicate pairs reverses it. -/
theorem pair_priority :
    let compareAt := RingAlkeneAuxiliary.coreRayComparison? (molecule pair) 5 [6] 5 8
      [(1,2),(2,3),(3,4),(4,5)]
    [[],[(2,3)],[(3,4)],[(2,3),(3,4)]].map
        (fun s => compareAt ([(1,2)] ++ s ++ [(4,5)])) =
      [some .gt,some .gt,some .gt,some .lt] := by decide +kernel

/-- Final public descriptor, from the explicit atom graph and integer coordinates. -/
theorem raw_pair :
    let read := RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule pair) (geometry pair false) 1 5
    [[],[(2,3)],[(3,4)],[(2,3),(3,4)]].map read =
      [some .capitalP, some .capitalP, some .capitalP, some .capitalM] := by decide +kernel

private def triple := interactionSample% "triple"
theorem raw_triple :
    let face : RingCoreCopies.Edges := [(2,3),(3,4),(4,5)]
    let read := RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule triple) (geometry triple false) 1 6
    face.sublists.all (fun s => read s == some (if s == face then .seqTrans else .seqCis)) := by decide +kernel

private def tripleFace : RingCoreCopies.Edges := [(2,3),(3,4),(4,5)]
private def tripleTrans (s : RingCoreCopies.Edges) : Bool :=
  decide (RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule triple) (geometry triple false) 1 6 s = some .seqTrans)

/-- Any model that fits every proper subchoice but has zero third-order
coefficient makes the wrong prediction on the full molecular face. -/
theorem triple_requires_order_three (model : RingCoreCopies.Edges → Bool)
    (fit : ∀ s, s.Sublist tripleFace → s.length < tripleFace.length → model s = tripleTrans s)
    (lowerOrder : RingCorePolicyChange.interaction model tripleFace = false) :
    model tripleFace ≠ tripleTrans tripleFace := by
  have table := List.all_eq_true.mp raw_triple
  have coeff : RingCorePolicyChange.interaction tripleTrans tripleFace = true := by
    rw [RingCorePolicyChange.interaction_congr tripleTrans (fun s => decide (s = tripleFace)) tripleFace (by
      intro s hs
      have h := beq_iff_eq.mp (table s (List.mem_sublists.mpr hs))
      unfold tripleTrans
      by_cases full : s = tripleFace <;> simp_all [tripleFace])]
    decide +kernel
  intro same
  have impossible := (RingCorePolicyChange.interaction_top_iff model tripleTrans tripleFace fit).mpr same
  simp [lowerOrder, coeff] at impossible

private def seven := interactionSample% "seven"

open private RingAlkeneAuxiliary.tetraOrderIn? from TetraStereo.Engine.RingAlkeneAuxiliary
private def sevenFront? (chosen : RingCoreCopies.Edges) : Option Nat := do
  let m := molecule seven
  let root ← RingCoreCopies.occurrenceTree? m (m.atomCount + 2) (canonicalCenterRoot 10)
  let axis : RingCoreCopies.Edges := [(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10)]
  let view := RingCoreCopies.project (RingCoreCopies.joins axis)
    (RingCoreCopies.joins ([(1,2)] ++ chosen ++ [(9,10)])) root
  let order ← RingAlkeneAuxiliary.tetraOrderIn? m view (RawMolecule.canonicalRoot 10 11)
  order.head?

/-- The production tetrahedral-order step at the near ring donor has the terminal
carbon first on all 127 proper subchoices, and the carbenium carbon first on the
full choice. The occurrence tree is constructed from the 101-atom graph. -/
theorem seven_near_donor :
    let face : RingCoreCopies.Edges := [(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9)]
    face.sublists.all (fun s => sevenFront? s == some (if s == face then 13 else 10)) := by decide +kernel

private def reverseAtoms (m : RawMolecule) : RawMolecule :=
  let rev := fun i => m.atomCount - 1 - i
  {m with atoms := m.atoms.reverse, bonds := m.bonds.reverse.map fun b =>
    {b with source := rev b.target, target := rev b.source}}

open private RingAlkeneAuxiliary.incidentAt? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.coreTree?
  from TetraStereo.Engine.RingAlkeneAuxiliary

/-- First unequal layer of the two complete, rerooted Rule 1a rays. Layer zero
contains the ray head. Missing entries represent empty layers. -/
private def firstDifference? (m : RawMolecule) (tree : RawMolecule.CanonicalSourceTree) (donor term opponent : Nat)
    (axis mask : RingCoreCopies.Edges) : Option (Nat × Ordering) := do
  let view := RingCoreCopies.project (RingCoreCopies.joins axis) (RingCoreCopies.joins mask) tree
  let sides ← RingAlkeneAuxiliary.incidentAt? [donor] none view
  let key := fun id => do
    let [r] := sides.filter (fun t =>
      let n := RingAlkeneAuxiliary.source t
      n.atom == id && !n.forcedLeaf) | none
    return (← RingCoreCopies.rayKey? m r).rule1a
  let l ← key term
  let r ← key opponent
  let cmp := RawMolecule.compareSparseCanonicalLayer RawMolecule.compareCIPAtomicLabel
  let n ← (List.range (max l.length r.length)).find? fun i => cmp (l[i]?.getD []) (r[i]?.getD []) != .eq
  return (n, cmp (l[n]?.getD []) (r[n]?.getD []))

private def checkFrontiers (s : Sample) (m : RawMolecule) (q : Nat) (axis : RingCoreCopies.Edges) : IO Unit := do
  let inner := axis.tail.dropLast
  let some tree := RingAlkeneAuxiliary.coreTree? m q axis | throw (IO.userError "no occurrence tree")
  for choice in inner.sublists do
    let nearest := inner.reverse.findIdx (fun e => !choice.contains e)
    let layer := min (nearest + 2) (inner.length + 1)
    let order := if choice == inner && s.name != "short-ring" then Ordering.lt else Ordering.gt
    let result := firstDifference? m tree (q+1) q (q+3) axis ([axis.head!] ++ choice ++ [axis.getLast!])
    unless result == some (layer,order) do
      throw (IO.userError s!"{s.name} choice={choice}: first unequal Rule 1a layer {repr result}")

private def expected (s : Sample) (n changed : Nat) (mirror : Bool) :=
  if s.name == "cancellation" then letter (if changed == 1 then "P" else "M") mirror
  else letter (if (if s.name == "either" then changed > 0 else changed == n) then s.full else s.base) mirror

def replay : IO Unit := do
  let tables ← IO.ofExcept rows
  unless tables.map (·.name) == ["pair","triple","short-ring","four","five","six","seven","cancellation","either"] do
    throw (IO.userError "unexpected interaction fixtures")
  let mut checks := 0
  for s in tables do
    let m := molecule s
    let [chain] := m.extendedDoubleBondChains | throw (IO.userError "expected one maximal axis")
    let p := chain.head!
    let q := chain.getLast!
    let inner := (chain.zip chain.tail).tail.dropLast
    let unmarked := {m with atoms := m.atoms.map fun a => {a with explicitHydrogens? := none}}
    if !s.zeroH.isEmpty then
      checkFrontiers s m q (chain.zip chain.tail)
      unless (RingCoreCopies.auxiliaryChain? unmarked p q).isNone do
        throw (IO.userError "underfilled carbon admitted without bracket H0")
    if s.name == "pair" then
      let flat : SpatialConfiguration := ⟨List.replicate m.atomCount ⟨0,0,0⟩⟩
      let refused := RingAlkeneAuxiliary.cumuleneInteriorInteraction? m flat p q
      unless refused [] none == some true && refused [inner.head!] none == some false do
        throw (IO.userError "refusal indicator on an admitted flat geometry")
    for mirror in [false,true] do
      let g := geometry s mirror
      let read := RingAlkeneAuxiliary.cumuleneInteriorChoice? m g p q
      let target := letter s.full mirror
      let base := letter s.base mirror
      unless base.isSome && target.isSome && RingAlkeneAuxiliary.cumuleneDescriptorFromRaw? m g p q == base do
        throw (IO.userError s!"baseline mismatch: {s.name} mirror={mirror}")
      for choice in inner.sublists do
        let actual := read choice
        unless actual == expected s inner.length choice.length mirror do
          throw (IO.userError s!"{s.name} mirror={mirror}, choice={choice}: {repr actual}")
        checks := checks + 1
      let coeff := RingAlkeneAuxiliary.cumuleneInteriorInteraction? m g p q
      unless coeff inner target == some (s.name != "short-ring" && s.name != "cancellation") &&
          (coeff [(p,p)] none).isNone && coeff [] none == some false do
        throw (IO.userError s!"interaction or face validity: {s.name}")
      let rev := fun i => m.atomCount - 1 - i
      let other := RingAlkeneAuxiliary.cumuleneInteriorChoice? (reverseAtoms m) ⟨g.positions.reverse⟩ (rev p) (rev q)
      for choice in [[],[inner.head!],inner] do
        let flipped := choice.reverse.map fun (a,b) => (rev b,rev a)
        unless other flipped == read choice &&
            RingAlkeneAuxiliary.cumuleneInteriorChoice? m g q p choice == read choice do
          throw (IO.userError s!"relabel or terminal reversal: {s.name}")
    IO.println s!"{s.name}: {inner.sublists.length} subsets per coordinate hand"
    (← IO.getStdout).flush
  IO.println s!"{checks} public molecular subset readings"
end CumuleneInteriorInteractions

assert_kernel_only CumuleneInteriorInteractions.triple_requires_order_three
assert_kernel_only CumuleneInteriorInteractions.raw_triple
assert_kernel_only CumuleneInteriorInteractions.seven_near_donor
assert_kernel_only CumuleneInteriorInteractions.raw_pair
assert_kernel_only CumuleneInteriorInteractions.pair_priority

def main := CumuleneInteriorInteractions.replay
