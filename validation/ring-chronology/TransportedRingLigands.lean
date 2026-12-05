import TetraStereo.Engine.RingDonorDemand
import Lean.Data.Json

/-! Two constitutionally identical cyclic ether ligands on CHF. Read the
central carbon from a tree constructed on either ligand. -/
namespace TransportedRingLigands
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

private def width (n : Nat) := 3*n-3
private def roots (n : Nat) := [3,3+width n]

def molecule (n : Nat) : RawMolecule := Id.run do
  let mut atoms := [AtomSpec.aliphatic .C,.aliphatic .F,.aliphatic .H]
  let mut edges : List (Nat × Nat) := [(0,1),(0,2)]
  for b in roots n do
    atoms := atoms ++ [.aliphatic .C,.aliphatic .O] ++ List.replicate (n-2) (.aliphatic .C) ++
      List.replicate (2*n-3) (.aliphatic .H)
    edges := edges ++ [(0,b),(b,b+n)] ++ (List.range n).map fun k => (b+k,b+(k+1)%n)
    for k in List.range (n-2) do
      let h := b+n+1+2*k
      edges := edges ++ [(b+2+k,h),(b+2+k,h+1)]
  return {atoms := atoms, bonds := edges.map (fun (a,b) => ⟨a,b,.single⟩)}

private def geometry (n : Nat) (center left right : Bool) : SpatialConfiguration :=
  let swap (x a b : Nat) := if x == a then b else if x == b then a else x
  let l := 3
  let r := 3+width n
  ⟨(List.range (molecule n).atomCount).map fun i =>
    let i := if center then swap i 1 2 else i
    let i := if left then swap i (l+1) (l+n) else i
    let t : ℚ := if right then swap i (r+1) (r+n) else i
    ⟨t,t*t/4,t*t*t/16⟩⟩

private def expected? (g : SpatialConfiguration) (n : Nat) :
    Option (Option RingNestedActivePair.Labels × String × String × String) := do
  let read := LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?)
  let hand := fun b => read [b+1,0,b+n-1,b+n]
  let l := 3
  let r := 3+width n
  let a ← hand l
  let b ← hand r
  let c ← read (if a == RS.R then [1,l,r,2] else [1,r,l,2])
  let k := pseudoRSOfRS c
  let value : Option RingNestedActivePair.Labels :=
    if a == b then none else some (.pseudoasymmetric k,.pseudoasymmetric k)
  let letter (v : RS) := if v == RS.R then "R" else "S"
  return (value,if a == b then "" else if k == PseudoRS.r then "r" else "s",letter a,letter b)

private def duplicateDepths? (m : RawMolecule) (root arm : Nat) (path : List Nat) : Option (List Nat) := do
  let t ← coreTree? m root []
  let rays ← donorRays? m root path t
  let a ← rays.find? (fun (ray : DonorRay) => ray.atom == arm)
  return a.key.sourceOccurrences.filterMap fun (_,n) =>
    match n.provenance with | .ringDuplicate d => some d | _ => none

private def runSize (n : Nat) (exportModels : Bool) : IO Unit := do
  let m := molecule n
  let l := 3
  let r := 3+width n
  for (origin,path,left,right) in [(0,[],1,1),(l,[0],0,2),(r,[0],2,0)] do
    unless duplicateDepths? m origin l path == some [left,left] &&
      duplicateDepths? m origin r path == some [right,right] do
      throw (IO.userError s!"incorrect duplicate depths for ring {n}, origin {origin}")
    if origin != 0 && (RingTwoSidedDonors.plan? m origin path).isSome then
      throw (IO.userError "expected stored-distance refusal")
  for b in roots n do
    -- Entering from the oxygen changes the first ring closure.
    if (RingClosureTransport.refocus? m (b+1) [b,0]).isSome then
      throw (IO.userError "transport accepted a changed closure")
  for center in [false,true] do
    for left in [false,true] do
      for right in [false,true] do
        let g := geometry n center left right
        let some (expected,label,a,b) := expected? g n | throw (IO.userError "geometry")
        let key := s!"{n}-{center.toNat}{left.toNat}{right.toNat}"
        for origin in roots n do
          unless RingClosureTransport.fromRaw? m g origin [0] == some expected do
            throw (IO.userError s!"transported result disagrees at {key}, origin {origin}")
        unless RingTwoSidedDonors.fromRaw? m g 0 [] == some expected do
          throw (IO.userError s!"direct result disagrees at {key}")
        if exportModels then
          let coords := g.positions.map fun p => [(16*p.x).num,(16*p.y).num,(16*p.z).num]
          let atoms := m.atoms.map fun x => match x.element with
            | .C => "C" | .F => "F" | .H => "H" | .O => "O" | _ => "?"
          IO.println (Lean.Json.mkObj [("key",Lean.toJson key),("atoms",Lean.toJson atoms),
            ("bonds",Lean.toJson (m.bonds.map fun e => [e.source,e.target])),("points16",Lean.toJson coords),
            ("sites",Lean.toJson [0,l,r]),("expected",Lean.toJson [label,a,b])]).compress
        else IO.println s!"{key} [{label}] {a} {b}"

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
/-- For this written molecule the transport certificate from either ring
attachment holds before any coordinates are supplied. -/
private theorem oxirane_accepts (right : Bool) :
    (RingClosureTransport.refocus? (molecule 3) (if right then 9 else 3) [0]).map Prod.fst = some 0 := by
  cases right <;> decide +kernel

theorem oxirane_all_geometries (right : Bool) (g : SpatialConfiguration) :
    RingClosureTransport.fromRaw? (molecule 3) g (if right then 9 else 3) [0] =
      RingTwoSidedDonors.fromRaw? (molecule 3) g 0 [] := by
  obtain ⟨⟨q,t⟩,found,eq⟩ := Option.map_eq_some_iff.mp (oxirane_accepts right)
  change q = 0 at eq
  subst q
  exact RingClosureTransport.refocus_descriptor found g

assert_kernel_only oxirane_all_geometries

private def signTable (left right center : RS) (o : List Nat) : Option RS :=
  if o = [4,0,5,6] then some left else if o = [10,0,11,12] then some right
  else if o = [1,3,9,2] then some center else if o = [1,9,3,2] then some center.swap else none

private def centerLabel (left right center : RS) : Option RingNestedActivePair.Labels :=
  let h := pseudoRSOfRS (if left == .R then center else center.swap)
  if left == right then none else some (.pseudoasymmetric h,.pseudoasymmetric h)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
private theorem three_signs_suffice (a b c : RS) :
    ((RingTwoSidedDonors.plan? (molecule 3) 0 []).bind fun p => p.labels? (signTable a b c)) =
      some (centerLabel a b c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem signTable_realized (g : SpatialConfiguration) (a b c : RS)
    (left : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [4,0,5,6] = some a)
    (right : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [10,0,11,12] = some b)
    (center : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [1,3,9,2] = some c) :
    ∀ o h, signTable a b c o = some h →
      LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) o = some h := by
  have swapped := LocalizedMarkedTerminalGaugeSwap.readback_swap23 (fun i => g.positions[i]?) 1 3 9 2
  rw [center] at swapped
  have agrees (o h) (hit : signTable a b c o = some h) :
      LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) o = some h := by
    unfold signTable at hit
    split at hit
    · subst o; cases hit; exact left
    split at hit
    · subst o; cases hit; exact right
    split at hit
    · subst o; cases hit; exact center
    split at hit
    · subst o; cases hit; exact swapped
    · contradiction
  exact agrees

/-- The complete central classification for all coordinates admitting these
three signed volumes. Inverting either terminal hand exchanges an exact tie
and a pseudoasymmetric center. The choice of construction arm is arbitrary. -/
theorem oxirane_descriptor (side : Bool) (g : SpatialConfiguration) (a b c : RS)
    (left : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [4,0,5,6] = some a)
    (right : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [10,0,11,12] = some b)
    (center : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [1,3,9,2] = some c) :
    RingClosureTransport.fromRaw? (molecule 3) g (if side then 9 else 3) [0] =
      some (centerLabel a b c) := by
  rw [oxirane_all_geometries side g]
  have agrees := signTable_realized g a b c left right center
  obtain ⟨p,plan,ok⟩ := Option.bind_eq_some_iff.mp (three_signs_suffice a b c)
  simpa [RingTwoSidedDonors.fromRaw?,plan] using p.labels_extend agrees ok

assert_kernel_only oxirane_descriptor

open RingAuxiliaryClosureChoice (Metric RootHand)

private def auxiliaryLabel (fromRight : Bool) (metric : Metric) (availability : RootHand) (a b c : RS) :
    Option RingNestedActivePair.Labels :=
  if metric == .auxiliary && availability == .measured then centerLabel a b c else
    let h := if fromRight == (metric == .auxiliary) then c else c.swap
    some (.chiral h,.chiral h.swap)

private def auxRead (m : RawMolecule) (root : Nat) (metric : Metric) (availability : RootHand)
    (hands : RingAlkeneDonors.Hands) := do
  let p ← RingAuxiliaryClosureChoice.plan? m root [0] metric availability
  p.labels? hands

set_option maxRecDepth 131072 in
set_option maxHeartbeats 24000000 in
private theorem fixedAuxSigns (right : Bool) (metric : Metric) (mode : RootHand) (a b c : RS) :
    auxRead (molecule 3) (if right then 9 else 3) metric mode (signTable a b c) =
      some (auxiliaryLabel right metric mode a b c) := by
  cases right <;> cases metric <;> cases mode <;> cases a <;> cases b <;> cases c <;> decide +kernel

/-- Both metrics and both original-root publication choices on the same
original digraph. No tree is reconstructed at the auxiliary carbon. -/
theorem oxirane_fixed_auxiliary (side : Bool) (metric : Metric) (mode : RootHand)
    (g : SpatialConfiguration) (a b c : RS)
    (left : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [4,0,5,6] = some a)
    (right : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [10,0,11,12] = some b)
    (center : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [1,3,9,2] = some c) :
    RingAuxiliaryClosureChoice.fromRaw? (molecule 3) g (if side then 9 else 3) [0] metric mode =
      some (auxiliaryLabel side metric mode a b c) := by
  have cert := fixedAuxSigns side metric mode a b c
  obtain ⟨p,plan,result⟩ := Option.bind_eq_some_iff.mp cert
  simpa [RingAuxiliaryClosureChoice.fromRaw?,plan] using p.labels_extend (signTable_realized g a b c left right center) result

private def attachmentOrder (side : Bool) : List Nat := if side then [10,0,11,12] else [4,0,5,6]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
private theorem attachment_plan (side : Bool) :
    ((RingTwoSidedDonors.plan? (molecule 3) (if side then 9 else 3) []).map fun p => (p.site,p.arms)) =
      some (.fixed (attachmentOrder side),[]) := by cases side <;> decide +kernel

open private RingAlkeneDonors.Site.labels? from TetraStereo.Engine.RingAlkeneDonors

/-- The original root itself requests no auxiliary profile in this molecule.
Changing the central auxiliary cannot propagate into its absolute assignment. -/
theorem oxirane_attachment (side : Bool) (g : SpatialConfiguration) :
    RingTwoSidedDonors.fromRaw? (molecule 3) g (if side then 9 else 3) [] =
      (LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) (attachmentOrder side)).map
        (fun h => some (.chiral h,.chiral h.swap)) := by
  obtain ⟨p,hit,eq⟩ := Option.map_eq_some_iff.mp (attachment_plan side)
  obtain ⟨site,arms,depth⟩ := p
  cases eq
  simp [RingTwoSidedDonors.fromRaw?,hit,RingTwoSidedDonors.Plan.labels?,RingAlkeneDonors.Site.labels?]
  cases LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) (attachmentOrder side) <;> rfl

assert_kernel_only oxirane_fixed_auxiliary
assert_kernel_only oxirane_attachment

private def auxCheck (n : Nat) : IO Unit := do
  let m := molecule n
  let l := 3
  let r := 3+width n
  for center in [false,true] do
    for left in [false,true] do
      for right in [false,true] do
        let g := geometry n center left right
        let read := LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?)
        let some a := read [l+1,0,l+n-1,l+n] | throw (IO.userError "left frame")
        let some b := read [r+1,0,r+n-1,r+n] | throw (IO.userError "right frame")
        let some c := read [1,l,r,2] | throw (IO.userError "central frame")
        for fromRight in [false,true] do
          let root := if fromRight then r else l
          for metric in [Metric.construction,.auxiliary] do
            for availability in [RootHand.withheld,.measured] do
              let label := auxiliaryLabel fromRight metric availability a b c
              let actual := RingAuxiliaryClosureChoice.fromRaw? m g root [0] metric availability
              let key := s!"{n}-{center.toNat}{left.toNat}{right.toNat} {root}"
              unless actual == some label do
                throw (IO.userError s!"fixed auxiliary {key}: {repr actual}, expected {repr label} {repr metric} {repr availability}")
              let word := match label.map Prod.fst with
                | none => "Unknown"
                | some (.chiral .R) => "R"
                | some (.chiral .S) => "S"
                | some (.pseudoasymmetric .r) => "r"
                | some (.pseudoasymmetric .s) => "s"
              let dist := if metric == .construction then "construction" else "auxiliary"
              let rootHand := if availability == .measured then "measured" else "withheld"
              IO.println s!"{key} {dist} {rootHand} {word}"


set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
/-- Both cyclic ether arms request stereo at the central carbon. Reversing
the query to either attachment makes its primary request list empty. -/
theorem oxirane_requests (metric : Metric) :
    RingDonorDemand.requestedAtRoot? (molecule 3) 0 metric = some [3,9] ∧
    RingDonorDemand.requestedAtRoot? (molecule 3) 3 metric = some [] ∧
    RingDonorDemand.requestedAtRoot? (molecule 3) 9 metric = some [] := by
  cases metric <;> decide +kernel

assert_kernel_only oxirane_requests

private def demandCheck (n : Nat) : IO Unit := do
  let m := molecule n
  let arms := roots n
  let g := geometry n false false false
  for metric in [Metric.construction,.auxiliary] do
    unless RingDonorDemand.requestedAtRoot? m 0 metric == some arms do
      throw (IO.userError s!"ring size {n}, central requests {repr (RingDonorDemand.requestedAtRoot? m 0 metric)}")
    for arm in arms do
      unless RingDonorDemand.requestedAtRoot? m arm metric == some [] do
        throw (IO.userError s!"ring size {n}, attachment requests at {arm}")
      for path in [[arm],[arm,arm+1],[arm,arm+n-1]] do
        let withheld := RingAuxiliaryClosureChoice.fromRaw? m g 0 path metric .withheld
        let measured := RingAuxiliaryClosureChoice.fromRaw? m g 0 path metric .measured
        unless withheld == measured do
          throw (IO.userError s!"ring size {n}, root hand changed auxiliary at {path}")
        if path == [arm] then
          let some h := LocalizedGenericMarkedRecalculation.readback?
            (fun i => g.positions[i]?) [arm+1,0,arm+n-1,arm+n] | throw (IO.userError "attachment frame")
          unless measured == some (some (.chiral h,.chiral h.swap)) do
            throw (IO.userError s!"ring size {n}, incorrect attachment label at {arm}: {repr measured}")
  IO.println s!"ring size {n}: central requests {arms}, both attachment request lists empty, 12 auxiliary comparisons passed"

end TransportedRingLigands

def main (args : List String) : IO Unit := do
  for n in List.range' 3 6 do
    if args.contains "--demand" then TransportedRingLigands.demandCheck n
    if args.contains "--auxiliary" then TransportedRingLigands.auxCheck n
    if !(args.contains "--demand" || args.contains "--auxiliary") then
      TransportedRingLigands.runSize n (args == ["--export"])
