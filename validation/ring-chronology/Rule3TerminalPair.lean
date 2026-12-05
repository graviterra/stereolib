import TetraStereo.Engine.RingAlkeneAuxiliary

/-! A doubly exocyclic oxygen heterocycle with a remote terminal vinyl group. -/
namespace Rule3TerminalPair
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary

private def mol (geminal : Bool) : RawMolecule where
  atoms := ([.C,.O,.C,.O,.C,.C,.F,.H,.C,.H,.C,.H,.H,
    if geminal then .H else .Cl] : List Element).map AtomSpec.aliphatic
  bonds := [(0,1),(1,2),(2,3),(3,0),(4,6),(4,7),(5,8),(5,9),(8,11),(10,12),(10,13)].map
    (fun (a,b) => ⟨a,b,.single⟩) ++ [(0,4),(2,5),(8,10)].map (fun (a,b) => ⟨a,b,.double⟩)

/-- Replace both terminal hydrogens by linear alkyl groups. The two
parameters count additional carbons after their first carbons 12 and 13. -/
private def alkyl (left right : Nat) : RawMolecule :=
  let base := mol true
  let extend := fun root start n => (List.range n).map fun j =>
    (⟨if j == 0 then root else start+j-1,start+j,.single⟩ : RawBond)
  let graph : RawMolecule := { atoms := base.atoms.take 12 ++ List.replicate (2+left+right) (.aliphatic .C)
                               bonds := base.bonds ++ extend 12 14 left ++ extend 13 (14+left) right }
  graph.withExplicitHydrogens

/-- The two CHFCl groups have the same constitution. Each carbon may
carry a hand, so exchanging the groups requires stereochemical evidence. -/
private def chiralPendants : RawMolecule :=
  let base := mol true
  let graph : RawMolecule := { atoms := base.atoms.take 12 ++
      ([.C,.C,.F,.Cl,.F,.Cl] : List Element).map AtomSpec.aliphatic
                               bonds := base.bonds ++ [(12,14),(12,15),(13,16),(13,17)].map
                                 (fun (p,q) => ⟨p,q,.single⟩) }
  graph.withExplicitHydrogens

/-- Two saturated ring paths rejoin at the methyl-bearing carbon. -/
private def returningArms : RawMolecule := RawMolecule.withExplicitHydrogens {
  atoms := List.replicate 9 (.aliphatic .C)
  bonds := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(3,8),(6,7)].map
    (fun (p,q) => ⟨p,q,.single⟩) ++ [⟨0,6,.double⟩] }

private def isotopeRing (left right : Option Nat) : RawMolecule :=
  let base := mol true
  let hydrogen := fun mass => { AtomSpec.aliphatic .H with isotope? := mass }
  {base with atoms := (base.atoms.set 6 (hydrogen left)).set 7 (hydrogen right)}

private def A : RingAlkeneAuxiliary.Frame := ⟨0,4,1,3,6,7⟩
private def B : RingAlkeneAuxiliary.Frame := ⟨2,5,1,3,8,9⟩
private def T : RingAlkeneAuxiliary.Frame := ⟨8,10,5,11,12,13⟩
private def bits (x y : Bool) (z : Option Bool) : Readings := [(A,some x),(B,some y),(T,z)]

/-- Atoms 1 and 3 are the two oxygen paths. The fluorine on atom 4 and
the vinyl carbon on atom 5 give the exterior references at the ring bonds.
At atom 10, substituting chlorine for H creates a third stereogenic alkene. -/
private def ez (x y : Bool) : AlkeneEZ := if x == y then .Z else .E

private def ringLabels (m : RawMolecule) (r : Readings) :=
  ((fromReadings? m r 0 4).map (fun v => (v.ez,v.left.rule3Sphere)),
   (fromReadings? m r 2 5).map (fun v => (v.ez,v.left.rule3Sphere)))

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The atom and bond records certify exactly the geminal-H positive control. -/
theorem terminal_witness :
    terminalPair (mol true) 10 8 = true ∧ terminalPair (mol false) 10 8 = false ∧
      terminalPair (mol true) 0 4 = false := by decide +kernel

private def coord (up : Bool) : SpatialConfiguration := ⟨
  [(0,0),(1,1),(2,0),(1,-1),(-1,0),(3,0),(-2,1),(-2,-1),(4,if up then 1 else -1),
   (4,if up then -1 else 1),(5,if up then 1 else -1),(4,if up then 2 else -2),
   (6,if up then 2 else -2),(6,0)].map fun (x,y) => ⟨x,y,0⟩⟩

private def alkylCoords (m : RawMolecule) (left right : Nat) (up : Bool) : SpatialConfiguration :=
  let sign : ℚ := if up then 1 else -1
  let chain := fun (n : Nat) (start delta : ℚ) => (List.range n).map fun j =>
    (⟨7+j,start+(j+1)*delta,0⟩ : CartesianPoint3)
  let heavy := (coord up).positions ++ chain left (2*sign) sign ++ chain right 0 (-sign)
  let hs := heavy.zipIdx.flatMap fun (p,i) =>
    let count := ((m.writtenNeighbors i).filter (fun j => heavy.length ≤ j)).length
    ([⟨p.x,p.y+3/10,1⟩,⟨p.x,p.y+3/10,-1⟩,⟨p.x+3/4,p.y-1/2,0⟩] : List CartesianPoint3).take count
  ⟨heavy ++ hs⟩

private def chiralCoords (first second : Bool) : SpatialConfiguration :=
  let z := fun (swap : Bool) => if swap then (-1 : ℚ) else 1
  ⟨(coord true).positions ++ [⟨31/5,2,z first⟩,⟨31/5,2,-z first⟩,⟨31/5,0,z second⟩,
    ⟨31/5,0,-z second⟩,⟨7,5/2,0⟩,⟨7,-1/2,0⟩]⟩

/-- Insert an equal number of methylenes in both arms without changing the
three written leaf positions on either donor. Indices 12 and 13 remain the
two donors. Each spacer has two explicit terminal hydrogens. -/
private def spacedDonors (k : Nat) (e : Element) (lo hi ordinary : Option Nat) : RawMolecule :=
  let base := chiralPendants
  let leaf := fun mass => { AtomSpec.aliphatic e with isotope? := mass }
  let atoms := [14,16].foldl (fun as i => as.set i (leaf lo)) base.atoms
  let atoms := [15,17].foldl (fun as i => as.set i (leaf hi)) atoms
  let atoms := [18,19].foldl (fun as i => as.set i (leaf ordinary)) atoms
  let path := fun (side : Nat) =>
    let route := 10 :: List.range' (20+side*k) k ++ [12+side]
    (route.zip route.tail).map fun (v,w) => (⟨v,w,.single⟩ : RawBond)
  let hs := (List.range (2*k)).flatMap fun j =>
    [⟨20+j,20+2*k+2*j,.single⟩,⟨20+j,21+2*k+2*j,.single⟩]
  { atoms := atoms ++ List.replicate (2*k) (.aliphatic .C) ++ List.replicate (4*k) (.aliphatic .H)
    bonds := (base.bonds.filter fun b => !(b.connects 10 12 || b.connects 10 13)) ++ path 0 ++ path 1 ++ hs }

private def spacedCoords (k : Nat) (x y : Bool) : SpatialConfiguration :=
  let base := chiralCoords x y
  let shifted := base.positions.zipIdx.map fun (p,i) =>
    if i < 12 then p else
    let sign : ℚ := if [12,14,15,18].contains i then 1 else -1
    {p with x := p.x+k, y := p.y+sign*k}
  let chain := fun (start sign : ℚ) => (List.range k).map fun j =>
    (⟨6+j,start+sign*j,0⟩ : CartesianPoint3)
  let cs := chain 2 1 ++ chain 0 (-1)
  let hs := cs.flatMap fun p => [{p with z := 1},{p with z := -1}]
  ⟨shifted ++ cs ++ hs⟩

/-- Each row is a carbon chain labelled by mass number, with zero for an
ordinary carbon. An empty chain denotes one terminal D. The four rows
attach in order at atoms 14, 15, 16 and 17. -/
private def branchedDonors (rows : List (List Nat)) (x y : Bool) : RawMolecule × SpatialConfiguration := Id.run do
  let mut raw := chiralPendants
  let mut points := (chiralCoords x y).positions
  let carbon := fun n => {AtomSpec.aliphatic .C with isotope? := if n == 0 then none else some n}
  for (labels,index) in rows.zipIdx do
    let anchor := 14 + index
    let seed := points.getD anchor ⟨0,0,0⟩
    match labels with
    | [] => raw := {raw with atoms := raw.atoms.set anchor {AtomSpec.aliphatic .H with isotope? := some 2}}
    | mass :: tail =>
      raw := {raw with atoms := raw.atoms.set anchor (carbon mass)}
      let mut prev := anchor
      for (isotope,j) in tail.zipIdx do
        let v := raw.atomCount
        raw := {raw with atoms := raw.atoms ++ [carbon isotope], bonds := raw.bonds ++ [⟨prev,v,.single⟩]}
        points := points ++ [{seed with x := seed.x+(j+1)/2, z := seed.z*(j+2)}]
        prev := v
  let m := raw.withExplicitHydrogens
  let hs := points.zipIdx.flatMap fun (p,i) =>
    let count := ((m.writtenNeighbors i).filter (fun j => raw.atomCount ≤ j)).length
    ([⟨p.x+1,p.y,p.z⟩,⟨p.x,p.y+1,p.z⟩,⟨p.x,p.y-1,p.z⟩] : List CartesianPoint3).take count
  return (m,⟨points ++ hs⟩)

/-- Put a second isotope-bearing tetrahedron one bond farther down each
arm. Its three outward points lie in a plane transverse to the incoming
bond. Exchanging H and D changes just that hand. -/
private def twoDonors (x y u v : Bool) : RawMolecule × SpatialConfiguration :=
  let base := spacedDonors 0 .H (some 2) (some 2) none
  let methyl := AtomSpec.aliphatic .C
  let d := {AtomSpec.aliphatic .H with isotope? := some 2}
  let atoms := (base.atoms.set 14 methyl).set 16 methyl
  let extra := [methyl,d,.aliphatic .H]
  let raw : RawMolecule := {atoms := atoms ++ extra ++ extra, bonds := base.bonds ++
    [(14,20),(14,21),(14,22),(16,23),(16,24),(16,25)].map fun (a,b) => ⟨a,b,.single⟩}
  let m := raw.withExplicitHydrogens
  let near := chiralCoords x y
  let far := fun i swap =>
    let p := near.positions.getD i ⟨0,0,0⟩
    let flip : ℚ := if swap then -1 else 1
    [⟨p.x+1,p.y+1,p.z⟩,⟨p.x+1,p.y-1,p.z+flip⟩,⟨p.x+1,p.y-1,p.z-flip⟩]
  let points : List CartesianPoint3 := near.positions ++ far 14 u ++ far 16 v
  let hs := [20,23].flatMap fun i =>
    let p := points.getD i ⟨0,0,0⟩
    [{p with x := p.x+1},{p with y := p.y+1},{p with y := p.y-1}]
  (m,⟨points ++ hs⟩)

/-- Each arm has either two CHFCl groups and a hydrogen or three CHFCl
groups. Opposite hands in a pair can make its parent methine r/s. -/
private def equivalentTwigs (three : Bool) (signs : List Bool) : RawMolecule × SpatialConfiguration :=
  let base := chiralPendants
  let twigs : List Nat := if three then [14,15,18,16,17,19] else [14,15,16,17]
  let atoms := twigs.foldl (fun acc i => acc.set i (.aliphatic .C)) base.atoms
  let leaves := ([.F,.Cl,.H] : List Element).map AtomSpec.aliphatic
  let bonds := twigs.zipIdx.flatMap fun (w,i) =>
    (List.range 3).map fun j => (⟨w,20+3*i+j,.single⟩ : RawBond)
  let near := chiralCoords false false
  let extra := (signs.zip twigs).flatMap fun (swapped,w) =>
    let p := near.positions.getD w ⟨0,0,0⟩
    let h : ℚ := if swapped then -1 else 1
    [⟨p.x+1,p.y+1,p.z⟩,⟨p.x+1,p.y-1,p.z+h⟩,⟨p.x+1,p.y-1,p.z-h⟩]
  ({atoms := atoms ++ (List.replicate twigs.length leaves).flatten, bonds := base.bonds ++ bonds},⟨near.positions ++ extra⟩)

private def renumberedBond (m : RawMolecule) (g : SpatialConfiguration) (a b : Nat) :=
  let rev := fun v => m.atomCount-1-v
  let reversed : RawMolecule := {
    atoms := m.atoms.reverse
    bonds := m.bonds.reverse.map fun e => ⟨rev e.target,rev e.source,e.kind⟩ }
  stereoFromRaw? reversed ⟨g.positions.reverse⟩ (rev b) (rev a)

/-- Test all subtree hands, including the four actual chemical ties. A
simultaneous reversal changes both the order of the twig records and the
indices of the reference frames. -/
private def replayEquivalentTwigs : IO Unit := do
  let mut counts := (0,0,0)
  for a in [false,true] do
    for b in [false,true] do
      for c in [false,true] do
        for d in [false,true] do
          let (m,g) := equivalentTwigs false [a,b,c,d]
          let l := a != b
          let r := c != d
          let expected : Option StereoOutcome :=
            if l != r then some (.alkene (if l then .E else .Z))
            else if l && a == c then some (.alkene (if a then .Z else .E))
            else if !l && a != c then some (.enantiomorphicDoubleBond (if a then .seqTrans else .seqCis))
            else none
          unless stereoFromRaw? m g 8 10 == expected && stereoFromRaw? m g 10 8 == expected &&
              renumberedBond m g 8 10 == expected do
            throw (IO.userError s!"incorrect equivalent-twig result for {repr [a,b,c,d]}, expected {repr expected}")
          counts := match expected with
            | some (.alkene _) => (counts.1+1,counts.2)
            | some (.enantiomorphicDoubleBond _) => (counts.1,counts.2.1+1,counts.2.2)
            | _ => (counts.1,counts.2.1,counts.2.2+1)
  unless counts == (10,2,4) do throw (IO.userError s!"incomplete equivalent-twig panel {counts}")
  IO.println "Equivalent CHFCl twigs gave ten ordinary descriptors, two sequence descriptors and four ties in both numberings."

/-- Actual reference selector at any shared hierarchical address. Two
opposite hands require both references. Three hands always have one majority. -/
theorem equivalent_fork_references (path : RingRetainedReferenceGroup.Path) (a b c : RS) :
    RingRetainedReferenceGroup.references [⟨path,a⟩,⟨path,b⟩] false =
      (if a = b then [a] else [.R,.S]) ∧
    RingRetainedReferenceGroup.references [⟨path,a⟩,⟨path,b⟩,⟨path,c⟩] false =
      [if a = b then a else c] := by
  have self : RingRetainedReferenceGroup.senior path path = false := by
    simp [RingRetainedReferenceGroup.senior]
  cases a <;> cases b <;> cases c <;>
    simp [RingRetainedReferenceGroup.references,RingRetainedReferenceGroup.hands,
      RingRetainedReferenceGroup.group,self] <;> decide

/-- If a singleton or a pair occupies the higher address at one sphere,
the lower occurrence(s) cannot contribute to the Rule 4b reference vote. -/
theorem partial_fork_references (high low : RingRetainedReferenceGroup.Path) (a b c : RS)
    (wins : RingRetainedReferenceGroup.senior high low = true)
    (loses : RingRetainedReferenceGroup.senior low high = false) :
    RingRetainedReferenceGroup.references [⟨low,a⟩,⟨high,b⟩,⟨low,c⟩] false = [b] ∧
    RingRetainedReferenceGroup.references [⟨high,a⟩,⟨low,b⟩,⟨high,c⟩] false =
      (if a = c then [a] else [.R,.S]) := by
  have self (p : RingRetainedReferenceGroup.Path) : RingRetainedReferenceGroup.senior p p = false := by
    simp [RingRetainedReferenceGroup.senior]
  cases a <;> cases b <;> cases c <;>
    simp [RingRetainedReferenceGroup.references,RingRetainedReferenceGroup.hands,
      RingRetainedReferenceGroup.group,self,wins,loses] <;> decide

/-- Three equivalent tetrahedra at each fork force one repeated hand. The
all-alike triad precedes a mixed one by Rule 4b. On a Rule 4b tie, the
majority hand decides Rule 5. Reversing the atom and bond order checks
independence from the position of the minority twig in the input. -/
private def replayThreeTwigs : IO Unit := do
  let triples := (List.range 8).map fun n => [n.testBit 0,n.testBit 1,n.testBit 2]
  let mut counts := (0,0,0)
  for x in triples do
    for y in triples do
      let (m,g) := equivalentTwigs true (x ++ y)
      let a := x.count true
      let b := y.count true
      let l := max a (3-a)
      let r := max b (3-b)
      let expected := if l != r then some (StereoOutcome.alkene (if l > r then .E else .Z))
        else if decide (a ≥ 2) != decide (b ≥ 2) then some (.enantiomorphicDoubleBond (if a ≥ 2 then .seqTrans else .seqCis))
        else none
      unless stereoFromRaw? m g 8 10 == expected &&
          renumberedBond m g 8 10 == expected do
        throw (IO.userError s!"three-twig comparison failed for {repr x}/{repr y}, expected {repr expected}")
      counts := if l != r then (counts.1+1,counts.2) else if expected.isSome then
        (counts.1,counts.2.1+1,counts.2.2) else (counts.1,counts.2.1,counts.2.2+1)
  unless counts == (24,20,20) do throw (IO.userError s!"incomplete three-twig panel {counts}")
  IO.println "Three CHFCl twigs per arm gave 24 ordinary, 20 sequence and 20 tied outcomes in both numberings."

/-- Split the earlier three equal branches by H/D/T at the three terminal
donors, without moving an atom. Both fork carbons now have strict physical
orders. Compare the three donor pairs in the T, D, H order at each fork. -/
private def replayIsotopeFork : IO Unit := do
  let triples := (List.range 8).map fun n => [n.testBit 0,n.testBit 1,n.testBit 2]
  let mut counts := (0,0,0)
  for x in triples do
    for y in triples do
      let (raw,g) := equivalentTwigs true (x ++ y)
      let atoms := ([(25,2),(28,3),(34,2),(37,3)] : List (Nat × Nat)).foldl
        (fun acc (i,n) => acc.set i {AtomSpec.aliphatic .H with isotope? := some n}) raw.atoms
      let m := {raw with atoms}
      if x == [false,false,false] && y == x then
        let l := invariantDonorOrder? m 10 [12] [(8,10)]
        let r := invariantDonorOrder? m 10 [13] [(8,10)]
        let hands := [l,r].mapM fun order => order >>= LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?)
        unless l == some [18,15,14,10] && r == some [19,17,16,10] && hands == some [.S,.R] do
          throw (IO.userError s!"wrong H/D/T fork frames {repr l}/{repr r} with hands {repr hands}")
      let left := x.reverse.map (!·)
      let right := y.reverse
      let c := compare left right
      let expected := if c == .eq then StereoOutcome.enantiomorphicDoubleBond .seqCis else
        .alkene (if c == .gt then .E else .Z)
      unless stereoFromRaw? m g 8 10 == some expected && renumberedBond m g 8 10 == some expected do
        throw (IO.userError s!"H/D/T fork failed for {repr x}/{repr y}: expected {repr expected}")
      counts := match c with
        | .gt => (counts.1+1,counts.2)
        | .lt => (counts.1,counts.2.1+1,counts.2.2)
        | .eq => (counts.1,counts.2.1,counts.2.2+1)
  unless counts == (28,28,8) do throw (IO.userError s!"incomplete H/D/T fork panel {counts}")
  IO.println "H/D/T branches gave 28 E, 28 Z and eight seqCis at fixed parent geometry in both numberings."

/-- Two equivalent isotope-bearing twigs and one distinct twig. At this
geometry the same Rule 4a activity and Rule 4c r/s comparisons apply to
both isotope placements. On a tie, Rule 5 reads the highest group whose
fixed R/S profiles differ. -/
private def replayPartiallyTiedForks : IO Unit := do
  let triples := (List.range 8).map fun n => (n.testBit 0,n.testBit 1,n.testBit 2)
  let asList := fun (t : Bool × Bool × Bool) => [t.1,t.2.1,t.2.2]
  for pairHigh in [false,true] do
    let mut counts := (0,0,0)
    for x in triples do
      for y in triples do
        let (raw,g) := equivalentTwigs true (asList x ++ asList y)
        let ds : List Nat := if pairHigh then [22,25,31,34] else [28,37]
        let atoms := ds.foldl (fun acc i => acc.set i {AtomSpec.aliphatic .H with isotope? := some 2}) raw.atoms
        let m := {raw with atoms}
        let rank := fun (left : Bool) (t : Bool × Bool × Bool) =>
          let mixed := t.1 != t.2.1
          [mixed.toNat, [t.1,t.2.1].count t.2.2, (mixed && (left == t.1)).toNat]
        let order := compare (rank true x) (rank false y)
        let fixed := fun (t : Bool × Bool × Bool) => if pairHigh && t.1 == t.2.1 then t.1 else t.2.2
        let expected := if order != .eq then some (StereoOutcome.alkene (if order == .gt then .E else .Z))
          else if fixed x != fixed y then some (.enantiomorphicDoubleBond (if fixed x then .seqTrans else .seqCis))
          else none
        unless stereoFromRaw? m g 8 10 == expected && renumberedBond m g 8 10 == expected do
          throw (IO.userError s!"partial fork {pairHigh}/{repr x}/{repr y}, expected {repr expected}")
        counts := if order != .eq then (counts.1+1,counts.2) else if expected.isSome then
          (counts.1,counts.2.1+1,counts.2.2) else (counts.1,counts.2.1,counts.2.2+1)
    unless counts == (48,8,8) do throw (IO.userError s!"missing partial-fork configurations {counts}")
  IO.println "Both H/H/D and D/D/H gave 48 ordinary, eight sequence and eight tied outcomes in both numberings."

private def replayTwoDonors : IO Unit := do
  let mut counts := (0,0,0)
  for x in [false,true] do
    for y in [false,true] do
      for u in [false,true] do
        for v in [false,true] do
          let (m,g) := twoDonors x y u v
          let hand := LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?)
          let some [s,h,t,k] := [[10,14,15,18],[12,20,21,22],[10,16,17,19],[13,23,24,25]].mapM hand |
            throw (IO.userError "degenerate two-donor coordinates")
          let leftLike := s == h
          let rightLike := t == k
          let expected := if leftLike != rightLike then some (StereoOutcome.alkene (if leftLike then .E else .Z))
            else if s == t then none else some (.enantiomorphicDoubleBond (if s == .R then .seqTrans else .seqCis))
          unless stereoFromRaw? m g 8 10 == expected && stereoFromRaw? m g 10 8 == expected do
            throw (IO.userError s!"wrong strand outcome for {repr [s,h,t,k]}, expected {repr expected}")
          counts := if leftLike != rightLike then (counts.1+1,counts.2) else
            if s == t then (counts.1,counts.2.1,counts.2.2+1) else (counts.1,counts.2.1+1,counts.2.2)
  unless counts == (8,4,4) do throw (IO.userError s!"incomplete two-donor panel {counts}")
  IO.println "Sixteen four-hand geometries gave eight ordinary E/Z, four sequence descriptors and four ties."

/-- Read the first deciding rule and sphere directly from the projected
donor components. The two comparisons can separate at different depths. -/
private def firstDonorDifference? (m : RawMolecule) (chosen : RingCoreCopies.Edges)
    (a b : Nat) : Option (Nat × Nat × Ordering) := do
  let tree ← RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 10)
  let view := RingCoreCopies.project (RingCoreCopies.joins [(8,10)]) (RingCoreCopies.joins chosen) tree
  let rays ← donorRays? m 10 [12] view
  let x ← rays.find? (fun r => r.atom == a)
  let y ← rays.find? (fun r => r.atom == b)
  let one := RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
  let c := one x.key.rule1a y.key.rule1a
  if c != .eq then
    let depth ← (List.range' 1 (max x.key.rule1a.length y.key.rule1a.length)).find? fun d =>
      one (x.key.rule1a.take d) (y.key.rule1a.take d) != .eq
    return (1,depth,c)
  guard (x.key.rule1b == y.key.rule1b && (donorRayBefore m x y || donorRayBefore m y x))
  let two := RawMolecule.compareSparseCanonicalLayers compare
  let depth ← (List.range' 1 (max x.key.rule2.length y.key.rule2.length)).find? fun d =>
    two (x.key.rule2.take d) (y.key.rule2.take d) != .eq
  return (2,depth,two x.key.rule2 y.key.rule2)

private def replayDonorSpheres : IO Unit := do
  let controls : List (List Nat × List Nat × Nat × Nat × Nat × Nat × Ordering) := [
    ([0],[],10,14,1,2,.gt),
    ([0],[13],14,15,2,1,.lt),
    ([0,0,0],[0,0,13],14,15,2,3,.lt),
    ([13,0,0],[0,0,0,0],14,15,1,4,.lt),
    ([0,13,0],[0,0,14],14,15,2,2,.gt)]
  for (a,b,i,j,rule,depth,order) in controls do
    let (m,_) := branchedDonors [a,b,a,b] false false
    for chosen in [[],[(8,10)]] do
      let observed := firstDonorDifference? m chosen i j
      unless observed == some (rule,depth,order) do
        throw (IO.userError s!"branches {a}/{b} at atoms {i}/{j}, copies {chosen}: {repr observed}")
  IO.println "Five donor comparisons separated at the expected rule and sphere under both core projections."

private def replayBranchedDonors : IO Unit := do
  let cases : List (List Nat × List Nat × Option Bool) := [
    ([0],[],some true), ([0],[13],some false), ([13],[0],some true),
    ([0,0,0],[0,0,13],some false), ([13,0,0],[0,0,0,0],some false),
    ([0,13,0],[0,0,14],some true), ([0,0],[0,0],none)]
  for (a,b,winner) in cases do
    for x in [false,true] do
      for y in [false,true] do
        let (m,g) := branchedDonors [a,b,a,b] x y
        let expectedOrder := winner.map fun first => if first then [10,14,15,18] else [10,15,14,18]
        let order := invariantDonorOrder? m 10 [12] [(8,10)]
        unless order == expectedOrder do
          throw (IO.userError s!"carbon chains {a}/{b} returned physical order {order}, expected {expectedOrder}")
        let label := if x != y then none else winner.map fun first =>
          StereoOutcome.enantiomorphicDoubleBond (if first != x then .seqCis else .seqTrans)
        unless stereoFromRaw? m g 8 10 == label && stereoFromRaw? m g 10 8 == label &&
            stereoFromRaw? m g 0 4 == some (.alkene .Z) && stereoFromRaw? m g 2 5 == some (.alkene .Z) do
          throw (IO.userError s!"branched donor bond assignment failed for {a}/{b}, {x}/{y}")
  for x in [false,true] do
    for y in [false,true] do
      let (m,g) := branchedDonors [[0,0],[0,13],[0,0],[0,0]] x y
      unless (RingAlkenePendantExchange.match? m 10 8).isNone &&
          stereoFromRaw? m g 8 10 == some (.alkene .E) do
        throw (IO.userError s!"one-sided isotope failed to preempt the donor hands, {x}/{y}")
  IO.println "32 branched-donor geometries passed the isotope, carbon-chain and endpoint controls."

/-- The numerical fork in P-92.3 and the 2018 Hanson proposal. The latter
uses the ordinary element's atomic weight whenever no isotope is specified.
These are the actual frozen values, in picodaltons. -/
theorem hydrogen_mass_conventions :
    CIPRule2MassData.rule2MassPico? 1 none = some 1007825031898 ∧
    CIPRule2MassData.rule2MassPico? 1 (some 1) = some 1007825031898 ∧
    CIPRule2MassData.Generated.ordinaryAtomicWeightPico? 1 = some 1008000000000 ∧
    (1007825031898 : Nat) < 1008000000000 := by decide +kernel

/-- Independent relative priorities for the fourteen spellings in this
panel. Carbon (the fourth ligand) lies between T and F. Ordinary chlorine
and bromine each lie between their two indicated nuclides. -/
private def replayLocalFrames : IO Unit := do
  let labels : List (Element × Option Nat × Nat) := [
    (.H,none,1),(.H,some 1,1),(.H,some 2,2),(.H,some 3,3),(.F,none,5),(.F,some 19,5),
    (.Cl,some 35,6),(.Cl,none,7),(.Cl,some 37,8),(.Br,some 79,9),(.Br,none,10),
    (.Br,some 81,11),(.I,none,12),(.I,some 127,12)]
  for x in labels do
    for y in labels do
      for z in labels do
        let leaves := [x,y,z]
        let m : RawMolecule := { atoms := [.aliphatic .C,.aliphatic .C] ++
                                   leaves.map fun (e,mass,_) => {AtomSpec.aliphatic e with isotope? := mass}
                                 bonds := [1,2,3,4].map fun a => ⟨0,a,.single⟩ }
        let ranks := 4 :: leaves.map fun row => row.2.2
        let expected := if ranks.Nodup then
          some ((ranks.zipIdx.mergeSort (fun a b => a.1 ≥ b.1)).map fun row => row.2+1) else none
        unless (RingAlkenePendantExchange.frame? m 0).map (·.order) == expected do
          throw (IO.userError s!"wrong local frame for {repr leaves}")
  IO.println "All 2744 ordered H, F, Cl, Br and I leaf triples matched their expected physical frames or ties."

private def replayDonors : IO Unit := do
  for (e,lo,hi) in [(Element.H,2,3),(.Br,79,81)] do
    for k in [0,1,3] do
      let m := spacedDonors k e (some lo) (some hi) none
      let some pair := RingAlkenePendantExchange.donorPair? m 10 8 |
        throw (IO.userError s!"missing exchange at spacer length {k}")
      unless pair.first.site.val == 12 && pair.second.site.val == 13 do
        throw (IO.userError "the exchange selected the wrong donors")
      let rev := fun i => m.atomCount-1-i
      let reversed : RawMolecule := { atoms := m.atoms.reverse
                                      bonds := m.bonds.reverse.map fun b => ⟨rev b.target,rev b.source,b.kind⟩ }
      for x in [false,true] do
        for y in [false,true] do
          let g := spacedCoords k x y
          let expected := if x != y then none else some (StereoOutcome.enantiomorphicDoubleBond
            (if x then .seqCis else .seqTrans))
          for (a,b,value) in [(0,4,some (.alkene .Z)),(2,5,some (.alkene .Z)),(8,10,expected)] do
            unless stereoFromRaw? m g a b == value &&
                stereoFromRaw? reversed ⟨g.positions.reverse⟩ (rev b) (rev a) == value do
              throw (IO.userError s!"isotope donor disagreement at {a},{b} with {k} spacers for {repr e}/{x}/{y}")
          if e == .H then
            for sites in [[18],[19],[18,19]] do
              let atoms := sites.foldl (fun as i => as.set i {AtomSpec.aliphatic .H with isotope? := some 1}) m.atoms
              let mixed := {m with atoms}
              for (a,b,value) in [(0,4,some (.alkene .Z)),(2,5,some (.alkene .Z)),(8,10,expected)] do
                unless stereoFromRaw? mixed g a b == value do
                  throw (IO.userError s!"protium spelling at {sites} changed the result at {a},{b}")
  let m := spacedDonors 0 .H (some 2) (some 3) none
  let (incident,rest) := m.bonds.partition fun b => b.source == 12 || b.target == 12
  for order in incident.permutations' do
    let permuted := {m with bonds := order ++ rest}
    unless (RingAlkenePendantExchange.frame? permuted 12).map (·.order) == some [10,15,14,18] &&
        stereoFromRaw? permuted (chiralCoords false false) 8 10 == some (.enantiomorphicDoubleBond .seqTrans) do
      throw (IO.userError "reordering the four bonds changed the physical hand")
  for (lo,hi) in [(1,3),(2,2),(2,999)] do
    let tied := spacedDonors 0 .H (some lo) (some hi) none
    unless (RingAlkenePendantExchange.frame? tied 12).isNone &&
        (stereoFromRaw? tied (chiralCoords false false) 8 10).isNone do
      throw (IO.userError s!"a missing or tied isotope mass received a hand at {lo}/{hi}")
  IO.println "24 isotope-donor geometries in both numberings, 36 explicit-protium geometries, 24 incident-bond orders and tied or missing masses passed."

def replay : IO Unit := do
  replayPartiallyTiedForks
  replayDonorSpheres
  replayBranchedDonors
  replayTwoDonors
  replayEquivalentTwigs
  replayThreeTwigs
  replayIsotopeFork
  replayLocalFrames
  replayDonors
  for x in [false,true] do
    for y in [false,true] do
      let result := some (ez x y,some 3)
      for terminal in [none,some false,some true] do
        let table := bits x y terminal
        unless ringLabels (mol true) table == (result,result) do
          throw (IO.userError "terminal methylene changed a ring ranking")
        for geminal in [false,true] do
          let m := mol geminal
          for (p,q) in [(0,4),(4,0),(2,5),(5,2)] do
            let partialReport := fromPartialReadings? m table p q
            let reference := fromReadings? m (bits x y (some (terminal.getD false))) p q
            unless partialReport.isSome && partialReport == reference &&
                partialReport.map Report.ez == some (ez x y) do
              throw (IO.userError s!"remote completion disagrees at {p},{q}")
        let chloro := mol false
        let measured := fromPartialReadings? chloro table 8 10
        unless measured.map Report.ez == terminal.map (fun cis => if cis then .E else .Z) do
          throw (IO.userError "queried vinyl chloride pairing must be supplied")
        unless (fromPartialReadings? (mol true) table 8 10).isNone do
          throw (IO.userError "terminal methylene received a descriptor")
      -- A truly required remote configuration can never be inferred from consensus.
      let missing : Readings := [(A,some x),(B,none),(T,some y)]
      unless (fromPartialReadings? (mol false) missing 0 4).isNone do
        throw (IO.userError "unresolved ring-end ranking was accepted")
  for n in [0,1,2,4] do
    let m := alkyl n n
    unless (RingAlkenePendantExchange.check? m 10 8).isSome do
      throw (IO.userError s!"equivalent chains of length {n+1} lack an exchange")
    for y in [false,true] do
      let result := some (ez true y,some 3)
      unless ringLabels m (bits true y none) == (result,result) do
        throw (IO.userError s!"nonstereogenic geminal alkyl groups blocked ring ranking at {n+1}")
  unless RingAlkeneConfiguration.supported chiralPendants &&
      (RingAlkenePendantExchange.check? chiralPendants 10 8).isNone &&
      !nonstereogenicBond chiralPendants 10 8 do
    throw (IO.userError "constitutionally matching CHFCl groups require their stereochemistry")
  unless RingAlkeneConfiguration.supported returningArms &&
      !nonstereogenicBond returningArms 0 6 do
    throw (IO.userError "ring paths rejoining at a substituted carbon were treated as detached")
  for x in [false,true] do
    for y in [false,true] do
      let label : Option StereoOutcome := if x != y then none else
        some (.enantiomorphicDoubleBond (if x then .seqCis else .seqTrans))
      let g := chiralCoords x y
      for (p,q) in [(0,4),(2,5)] do
        let report := fromRaw? chiralPendants g p q
        unless report.map (fun v => (v.ez,v.left.rule3Sphere)) == some (.Z,some 3) &&
            stereoFromRaw? chiralPendants g p q == some (.alkene .Z) do
          throw (IO.userError s!"remote CHFCl hands blocked the earlier sphere at {p},{q} for {x},{y}")
      unless stereoFromRaw? chiralPendants g 8 10 == label do
        throw (IO.userError s!"CHFCl donor hands did not reproduce the sequence label for {x},{y}")
  let unequal := alkyl 0 1
  unless (RingAlkenePendantExchange.check? unequal 10 8).isNone do
    throw (IO.userError "unequal alkyl groups received an exchange")
  for y in [false,true] do
    let result := some (ez true y,some 3)
    unless ringLabels unequal (bits true y (some false)) == (result,result) &&
        ((fromReadings? unequal (bits true y (some false)) 8 10).map Report.ez == some .Z) do
      throw (IO.userError "unequal alkyl groups must retain their own configuration")
  for (l,r) in [(0,0),(1,1),(4,4),(0,1)] do
    let m := alkyl l r
    for up in [true,false] do
      let g := alkylCoords m l r up
      let label : StereoOutcome := .alkene (if up then .Z else .E)
      unless g.positions.length == m.atomCount && stereoFromRaw? m g 0 4 == some label &&
          stereoFromRaw? m g 2 5 == some label &&
          stereoFromRaw? m g 8 10 == (if l == r then none else some (.alkene .Z)) do
        throw (IO.userError s!"Jmol alkyl coordinates disagree at {l+1},{r+1}")
  for up in [true,false] do
    let label : StereoOutcome := .alkene (if up then .Z else .E)
    for geminal in [false,true] do
      let m := mol geminal
      for (p,q) in [(0,4),(2,5)] do
        unless stereoFromRaw? m (coord up) p q == some label do
          throw (IO.userError "spatial assignment disagrees with Jmol")
      let vinyl := stereoFromRaw? m (coord up) 8 10
      unless vinyl == (if geminal then none else some (.alkene .Z)) do
        throw (IO.userError "vinyl assignment disagrees with Jmol")
  for (left,right) in [(some 2,none),(none,some 2),(some 2,some 3),(some 2,some 2)] do
    let m := isotopeRing left right
    unless RingAlkeneConfiguration.supportedWithIsotopes m do
      throw (IO.userError "missing known isotope mass")
    let leftSenior := left.getD 1 > right.getD 1
    for up in [true,false] do
      let g := coord up
      let label : Option StereoOutcome := if left == right then none else
        some (.alkene (if up == decide leftSenior then .Z else .E))
      for (p,q) in [(0,4),(2,5)] do
        unless stereoFromRaw? m g p q == label do
          throw (IO.userError s!"isotope-dependent E/Z mismatch at {p},{q} for {left}/{right} and {up}")
      unless (stereoFromRaw? m g 8 10).isNone do
        throw (IO.userError "remote terminal methylene received an isotope-dependent descriptor")
      if left != right then
        let rightRank := (fromRaw? m g 0 4).map (fun v => (v.right.senior,v.right.rule3Sphere))
        unless rightRank == some (if decide leftSenior then 6 else 7,none) do
          throw (IO.userError "wrong physical isotope reference")
  let unknown := isotopeRing (some 999) none
  unless !RingAlkeneConfiguration.supportedWithIsotopes unknown &&
      (stereoFromRaw? unknown (coord true) 0 4).isNone do
    throw (IO.userError "unknown isotope mass entered the reader")
  IO.println "Rule 3 terminal and multi-atom exchanges, remote completions, target erasures and isotope-dependent coordinate controls passed."

end Rule3TerminalPair

assert_kernel_only Rule3TerminalPair.terminal_witness
assert_kernel_only Rule3TerminalPair.hydrogen_mass_conventions

assert_kernel_only Rule3TerminalPair.equivalent_fork_references
assert_kernel_only Rule3TerminalPair.partial_fork_references

def main := Rule3TerminalPair.replay
