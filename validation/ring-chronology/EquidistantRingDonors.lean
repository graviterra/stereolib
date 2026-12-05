import TetraStereo.Engine.RingAlkeneAuxiliary

/-! Two saturated rings attach to the same vinyl carbon. Each remote
CHD occurs on two equally ranked paths to the antipodal site. -/
namespace EquidistantRingDonors
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary

/-- Explicit atoms are numbered by ring, with each carbon followed by its hydrogens. -/
def specimen (n : Nat) (mask : Nat) : RawMolecule × SpatialConfiguration := Id.run do
  let mut atoms := [.aliphatic .C,.aliphatic .C,.aliphatic .F,.aliphatic .H]
  let face : ℚ := if mask.testBit 4 then -1 else 1
  let mut points : List CartesianPoint3 := [⟨0,0,0⟩,⟨2,0,0⟩,⟨3,face,0⟩,⟨3,-face,0⟩]
  let mut bonds : List RawBond := [⟨0,1,.double⟩,⟨1,2,.single⟩,⟨1,3,.single⟩]
  for arm in [0,1] do
    let mut ring : List Nat := []
    let offset : ℚ := if arm == 0 then n*n+1 else -((n:ℚ)*n+1)
    for i in List.range n do
      let v := atoms.length
      ring := ring ++ [v]
      atoms := atoms ++ [.aliphatic .C]
      let d := min i (n-i)
      let x := -1-(d:ℚ)
      let rise : ℚ := d*(n-2*d)
      let y := offset + (if i ≤ n/2 then rise else -rise)
      points := points ++ [⟨x,y,0⟩]
      let chd := i == n/2
      let z : ℚ := if i == 0 && mask.testBit (2*arm) || chd && mask.testBit (2*arm+1) then -1 else 1
      atoms := atoms ++ [{AtomSpec.aliphatic .H with isotope? := if chd then some 2 else none}]
      points := points ++ [⟨x,y,z⟩]
      bonds := bonds ++ [⟨v,v+1,.single⟩]
      if i == 0 then bonds := bonds ++ [⟨0,v,.single⟩] else
        atoms := atoms ++ [.aliphatic .H]
        points := points ++ [⟨x,y,-z⟩]
        bonds := bonds ++ [⟨v,v+2,.single⟩]
    for (v,w) in ring.zip (ring.tail ++ ring.take 1) do
      bonds := bonds ++ [⟨v,w,.single⟩]
  return ({atoms := atoms, bonds := bonds},⟨points⟩)

private def carbon (base i : Nat) := if i == 0 then base else base+3*i-1

/-- The two independent measurements in one ring. A second visit to the
distal atom reverses the carbon rays. The alternative attachment order
exchanges the middle two priorities. -/
structure RingFrames where
  incoming : Nat
  first : Nat
  lastRay : Nat
  hydrogen : Nat
  nearA : Nat
  nearB : Nat
  deuterium : Nat
  protium : Nat

def ringAt (n base : Nat) : RingFrames :=
  let k := n/2
  ⟨0,carbon base 1,carbon base (n-1),base+1,carbon base (k-1),carbon base (k+1),
    carbon base k+1,carbon base k+2⟩

def RingFrames.rows (f : RingFrames) (a b : RS) : List (List Nat × RS) :=
  [([f.incoming,f.first,f.lastRay,f.hydrogen],a),([f.incoming,f.lastRay,f.first,f.hydrogen],a.swap),
   ([f.nearA,f.nearB,f.deuterium,f.protium],b),([f.nearB,f.nearA,f.deuterium,f.protium],b.swap)]

def RingFrames.Reads (f : RingFrames) (g : LocalizedGenericMarkedRecalculation.Geometry) (a b : RS) :=
  LocalizedGenericMarkedRecalculation.readback? g [f.incoming,f.first,f.lastRay,f.hydrogen] = some a ∧
  LocalizedGenericMarkedRecalculation.readback? g [f.nearA,f.nearB,f.deuterium,f.protium] = some b

private theorem RingFrames.rows_sound (f : RingFrames) (g : LocalizedGenericMarkedRecalculation.Geometry)
    (a b : RS) (ok : f.Reads g a b) (o : List Nat) (h : RS) (mem : (o,h) ∈ f.rows a b) :
    LocalizedGenericMarkedRecalculation.readback? g o = some h := by
  simp only [RingFrames.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ok.1
  · rw [LocalizedMarkedTerminalGaugeSwap.readback_swap23,ok.1]; rfl
  · exact ok.2
  · rw [LocalizedMarkedTerminalGaugeSwap.readback_swap12,ok.2]; rfl

private def secondBase (n : Nat) := 4+3*n-1
private def axes (n : Nat) : RingAlkeneAuxiliary.Frame := ⟨0,1,4,secondBase n,2,3⟩
private def rows (n : Nat) (a b c d : RS) :=
  (ringAt n 4).rows a b ++ (ringAt n (secondBase n)).rows c d

private def verdict (r s : Bool) : RingRetainedStereoDecision.Result :=
  if r == s then ⟨none,0⟩ else ⟨some .lower,if r then 1 else -1⟩

/-- Finite checks of the public graph plan and of all independent physical
hands. The mirror is evaluated from the same table by reversing each hand. -/
def Certificate (n : Nat) (m : RawMolecule) (pair : ForkTrees) : Prop :=
  frames m = [axes n] ∧ (∀ t, bondPlan? m [(axes n,t)] 0 1 =
    some (.coupled (axes n) (.donors (m.atomCount+2) pair.left pair.right) .ranked)) ∧
  ∀ a b c d : RS, ∀ rev : Bool,
    let read := fun o => if rev then ((rows n a b c d).lookup o).map RS.swap else (rows n a b c d).lookup o
    RingAlkeneDonors.compareHands? (m.atomCount+2) pair.left pair.right read =
      some (verdict (a == b) (c == d))

private instance : Fintype RS where
  elems := {.R,.S}
  complete x := by cases x <;> decide

private instance (n : Nat) (m : RawMolecule) (pair : ForkTrees) : Decidable (Certificate n m pair) := by
  unfold Certificate
  infer_instance

def certify (n : Nat) (m : RawMolecule) : Bool :=
  (saturatedRingTrees? m 0 1).any (fun pair => decide (Certificate n m pair))

theorem certify_iff (n : Nat) (m : RawMolecule) : certify n m = true ↔
    ∃ pair, saturatedRingTrees? m 0 1 = some pair ∧ Certificate n m pair := by
  cases eqn : saturatedRingTrees? m 0 1 <;> simp [certify,eqn]

/-- The descriptor depends only on four actual signed tetrahedra and one
alkene face. Exactly one changed local hand exchanges that ring's r/s.
Equal relative configurations tie. -/
theorem public_relative_configuration (n : Nat) (m : RawMolecule) (pair : ForkTrees)
    (cert : Certificate n m pair) (g : SpatialConfiguration) (size : g.positions.length = m.atomCount)
    (a b c d : RS) (cis : Bool) (left : (ringAt n 4).Reads (fun i => g.positions[i]?) a b)
    (right : (ringAt n (secondBase n)).Reads (fun i => g.positions[i]?) c d)
    (face : (axes n).measure (fun i => g.positions[i]?) = some cis) :
    stereoFromRaw? m g 0 1 = (if (a == b) == (c == d) then none else
      some (.alkene (if (a == b) == cis then .Z else .E))) := by
  let read : RingAlkeneDonors.Hands := fun o => (rows n a b c d).lookup o
  have realizes (o h) (hit : read o = some h) : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) o = some h := by
    obtain ⟨pre,post,listed,_⟩ := List.lookup_eq_some_iff.mp hit
    have mem : (o,h) ∈ rows n a b c d := by rw [listed]; simp
    rcases List.mem_append.mp mem with l | r
    · exact RingFrames.rows_sound _ _ _ _ left o h l
    · exact RingFrames.rows_sound _ _ _ _ right o h r
  have original := cert.2.2 a b c d false
  have mirrored := cert.2.2 a b c d true
  simp only [Bool.false_eq_true,if_false] at original
  simp only [if_true] at mirrored
  have law := stereoFromRaw_of_hands m g 0 1 (axes n) _ pair.left pair.right read _ _ cis size
    (by simp [cert.1,face,cert.2.1]) face realizes original mirrored
  rw [law]
  cases a <;> cases b <;> cases c <;> cases d <;> cases cis <;> rfl

private def silentLeaf : RingAlkeneDonors.Tree := .node .absent .nil

/-- A methylene contributes two equivalent H leaves and the continuing
carbon incidence, which can end at the terminal ring duplicate. -/
private def methylenes : Nat → RingAlkeneDonors.Tree → RingAlkeneDonors.Tree
  | 0,t => t
  | k+1,t => .node .absent (.ofList [(0,0,silentLeaf),(0,0,silentLeaf),(2,2,methylenes k t)])

/-- The antipodal donor is reached twice. Both traversals have the same
earlier-rule sibling ranks, and exchange the two ordered physical carbon rays. -/
private def antipodalArm (n base : Nat) : RingAlkeneDonors.Tree :=
  let f := ringAt n base
  let count := n/2-1
  let visit := fun a b => methylenes count (.node (.fixed [a,b,f.deuterium,f.protium])
    (.ofList [(1,1,silentLeaf),(0,0,silentLeaf),(2,2,methylenes count silentLeaf)]))
  let rays := [⟨0,3,none⟩,⟨f.hydrogen,0,some 0⟩,⟨f.first,1,some 1⟩,⟨f.lastRay,1,some 2⟩]
  .node (.dependent rays) (.ofList [(0,0,silentLeaf),(1,1,visit f.nearA f.nearB),(1,1,visit f.nearB f.nearA)])

private def antipodalPair (n : Nat) : ForkTrees :=
  ⟨4,secondBase n,antipodalArm n 4,antipodalArm n (secondBase n)⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 6000000 in
theorem cyclobutyl_certificate : Certificate 4 (specimen 4 0).1 (antipodalPair 4) := by
  constructor
  · decide +kernel
  constructor
  · rintro (_ | ⟨_ | _⟩) <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 6000000 in
/-- On the actual six-membered ring hierarchy every assignment and its
reflection tie through Rule 4b. Unequal relative configurations first
separate at Rule 4c, and equal configurations tie through Rule 5. -/
theorem cyclohexyl_hands : ∀ a b c d : RS, ∀ rev : Bool,
    let read := fun o => if rev then ((rows 6 a b c d).lookup o).map RS.swap else (rows 6 a b c d).lookup o
    RingAlkeneDonors.compareHands? 40 (antipodalPair 6).left (antipodalPair 6).right read =
      some (verdict (a == b) (c == d)) := by decide +kernel

private def reversed (m : RawMolecule) : RawMolecule :=
  let rev := fun i => m.atomCount-1-i
  {m with atoms := m.atoms.reverse, bonds := m.bonds.reverse.map fun e => ⟨rev e.target,rev e.source,e.kind⟩}

/-- Both alkene carbons carry two independent antipodally substituted rings. -/
private def fourRings (n : Nat) (a b : Nat) : RawMolecule × SpatialConfiguration :=
  let (m,l) := specimen n a
  let (_,r) := specimen n b
  let armAtoms := m.atoms.drop 4
  let fromArm := m.bonds.filter fun e => max e.source e.target ≥ 4
  let transplant := fun (side : Nat) (e : RawBond) =>
    let atom := fun v => if v == 0 then side else 2 + side*armAtoms.length + (v-4)
    (⟨atom e.source,atom e.target,e.kind⟩ : RawBond)
  let mol : RawMolecule := {m with
    atoms := m.atoms.take 2 ++ armAtoms ++ armAtoms
    bonds := [⟨0,1,.double⟩] ++ fromArm.map (transplant 0) ++ fromArm.map (transplant 1)}
  (mol,⟨l.positions.take 2 ++ l.positions.drop 4 ++ (r.positions.drop 4).map (fun p => {p with x := 2-p.x})⟩)

private def replayFour : IO Unit := do
  for n in [4,6] do
    for m in List.range 16 do
      let mask := fun k => (m.testBit k).toNat*2 + (m.testBit (k+1)).toNat*8
      let (mol,g) := fourRings n (mask 0) (mask 2)
      let (a,b,c,d) := (m.testBit 0,m.testBit 1,m.testBit 2,m.testBit 3)
      let expected : Option StereoOutcome := if a == b || c == d then none else
        some (.alkene (if a == c then .Z else .E))
      unless stereoFromRaw? mol g 0 1 == expected && stereoFromRaw? (reversed mol)
          ⟨g.positions.reverse⟩ (mol.atomCount-1) (mol.atomCount-2) == expected do
        throw (IO.userError s!"four rings of size {n}, distal placements {m}, expected {repr expected}")
    IO.println s!"All 16 four-ring configurations at ring size {n} passed in both numberings."

/-- Replace the two distal deuteriums and the vinyl fluorine by fully
written methyl groups on the same rays. The result is a hydrocarbon. -/
private def methylAnalogue (n mask : Nat) : RawMolecule × SpatialConfiguration := Id.run do
  let (m,g) := specimen n mask
  let mut atoms := m.atoms
  let mut bonds := m.bonds
  let mut points := g.positions
  for v in [2,(ringAt n 4).deuterium,(ringAt n (secondBase n)).deuterium] do
    let p := points.getD v ⟨0,0,0⟩
    atoms := atoms.set v (.aliphatic .C)
    for (dx,dy) in [(1,0),(0,1),(-1,-1)] do
      bonds := bonds ++ [⟨v,atoms.length,.single⟩]
      atoms := atoms ++ [.aliphatic .H]
      points := points ++ [⟨p.x+dx,p.y+dy,p.z+1⟩]
  return ({m with atoms := atoms,bonds := bonds},⟨points⟩)

private def controls : IO Unit := do
  let (m,g) := specimen 6 8
  let l := ringAt 6 4
  let r := ringAt 6 (secondBase 6)
  let eraseD := fun (graph : RawMolecule) v => {graph with atoms := graph.atoms.set v (.aliphatic .H)}
  let one := eraseD m r.deuterium
  let flat := fun (ids : List Nat) => (⟨(g.positions.zipIdx.map fun (p,i) =>
    if ids.contains i then {p with z := 0} else p)⟩ : SpatialConfiguration)
  unless stereoFromRaw? (eraseD one l.deuterium) g 0 1 == none &&
      stereoFromRaw? one g 0 1 == some (.alkene .Z) &&
      stereoFromRaw? (eraseD m l.deuterium) g 0 1 == some (.alkene .E) &&
      stereoFromRaw? m (flat [l.hydrogen]) 0 1 == none &&
      stereoFromRaw? m (flat [r.deuterium,r.protium]) 0 1 == none do
    throw (IO.userError "H/H, earlier isotope priority or coplanar tetrahedron control failed")
  for (mask,expected) in [(0,none),(2,some (StereoOutcome.alkene .E)),(8,some (.alkene .Z)),(10,none)] do
    let (hydro,geom) := methylAnalogue 4 mask
    unless stereoFromRaw? hydro geom 0 1 == expected && stereoFromRaw? (reversed hydro)
        ⟨geom.positions.reverse⟩ (hydro.atomCount-1) (hydro.atomCount-2) == expected do
      throw (IO.userError s!"hydrocarbon methyl analogue, mask {mask}")
  IO.println "H/H, one-sided isotope, coplanar donor and all-hydrocarbon methyl controls passed."

private def replay : IO Unit := do
  controls
  replayFour
  for n in [4,6,8,10] do
    let (base,_) := specimen n 0
    let some pair := saturatedRingTrees? base 0 1 | throw (IO.userError s!"no hierarchy for n={n}")
    unless pair == antipodalPair n do throw (IO.userError s!"unexpected occurrence tree for ring size {n}")
    unless certify n base do throw (IO.userError s!"four-hand certificate rejected ring size {n}")
    for mask in List.range 32 do
      let (m,g) := specimen n mask
      let rLeft := mask.testBit 0 == mask.testBit 1
      let rRight := mask.testBit 2 == mask.testBit 3
      let expected : Option StereoOutcome := if rLeft == rRight then none else
        some (.alkene (if rLeft != mask.testBit 4 then .Z else .E))
      let geom := fun i => g.positions[i]?
      let some first := RingAlkeneDonors.compareTrees? (m.atomCount+2) pair.left pair.right geom
        | throw (IO.userError s!"undefined priority for n={n}, mask={mask}")
      let rule := if rLeft == rRight then none else some RingRetainedStereoDecision.Rule.lower
      unless first.rule == rule && compare first.score 0 == compare rLeft rRight do
        throw (IO.userError s!"n={n}, mask={mask}, first difference {repr first}")
      unless stereoFromRaw? m g 0 1 == expected &&
        stereoFromRaw? (reversed m) ⟨g.positions.reverse⟩ (m.atomCount-1) (m.atomCount-2) == expected do
        throw (IO.userError s!"n={n}, mask={mask}, expected {repr expected}")
    IO.println s!"Ring size {n}: all 32 parent-H, distal-D and F placements passed in both atom numberings."
end EquidistantRingDonors

assert_kernel_only EquidistantRingDonors.cyclohexyl_hands
assert_kernel_only EquidistantRingDonors.cyclobutyl_certificate
assert_kernel_only EquidistantRingDonors.public_relative_configuration

def main := EquidistantRingDonors.replay
