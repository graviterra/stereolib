import TetraStereo.Engine.RingAlkeneAuxiliary
/-! Both alkene ligands traverse the same saturated cycle in opposite directions.
H/D substitutions distinguish tetrahedral donors without changing Rule 1a. -/
namespace RejoiningCycle
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
def molecule (n : Nat) (marks : List Nat) : RawMolecule := Id.run do
  let ring := List.range n
  let edges := ring.map fun i => (⟨i,(i+1)%n,.single⟩ : RawBond)
  let mut atoms := List.replicate (n+1) (AtomSpec.aliphatic .C) ++ [.aliphatic .F,.aliphatic .H]
  let mut bonds := edges ++ [⟨0,n,.double⟩,⟨n,n+1,.single⟩,⟨n,n+2,.single⟩]
  for i in ring.tail do
    let h := atoms.length
    atoms := atoms ++ [{AtomSpec.aliphatic .H with isotope? := if marks.contains i then some 2 else none},.aliphatic .H]
    bonds := bonds ++ [⟨i,h,.single⟩,⟨i,h+1,.single⟩]
  return {atoms := atoms, bonds := bonds}
private def geom (n : Nat) (negative : List Nat) : SpatialConfiguration :=
  let ring := (List.range n).map fun i =>
    let d := min i (n-i)
    let y : ℚ := d*(n-2*d)
    (⟨-(d : ℚ),if i ≤ n/2 then y else -y,0⟩ : CartesianPoint3)
  let hs := ring.tail.zipIdx.flatMap fun (p,j) =>
    let z : ℚ := if negative.contains (j+1) then -1 else 1
    [{p with z := z},{p with z := -z}]
  ⟨ring ++ [⟨1,0,0⟩,⟨2,1,0⟩,⟨2,-1,0⟩] ++ hs⟩

/-- Four physical neighbours of each donor, in order along the forward
ring traversal. The two carbon priorities exchange on its return. -/
def ringFrames (n : Nat) (marks : List Nat) :=
  marks.map fun i => ((i+n-1)%n,(i+1)%n,n+3+2*(i-1),n+4+2*(i-1))

def axis (n : Nat) : RingAlkeneAuxiliary.Frame := ⟨0,n,1,n-1,n+1,n+2⟩

def forwardFrames (n : Nat) (marks : List Nat) :=
  (ringFrames n marks).map fun (a,b,c,d) => [a,b,c,d]

private def plan (n : Nat) (marks : List Nat) : BondPlan :=
  let back := (ringFrames n marks).reverse.map fun (a,b,c,d) => [b,a,c,d]
  .coupled (axis n) (.ordered (forwardFrames n marks) back) .ranked

/-- A graph-level certificate covering every possible target-face input,
including an unavailable measurement. -/
def UniformPlan (n : Nat) (marks : List Nat) : Prop :=
  frames (molecule n marks) = [axis n] ∧
  ∀ t, bondPlan? (molecule n marks) [(axis n,t)] 0 n = some (plan n marks)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem cyclobutane_plan : UniformPlan 4 [2] := by
  constructor
  · decide +kernel
  · rintro (_ | ⟨_ | _⟩) <;> decide +kernel

theorem cyclohexane_three_donor_plan : UniformPlan 6 [1,3,5] := by
  constructor
  · decide +kernel
  · rintro (_ | ⟨_ | _⟩) <;> decide +kernel

theorem cyclopentane_four_donor_plan : UniformPlan 5 [1,2,3,4] := by
  constructor
  · decide +kernel
  · rintro (_ | ⟨_ | _⟩) <;> decide +kernel

/-- From the original bonds and one coordinate table, derive both directions
of the ligand comparison using only the forward physical donor readings. -/
theorem public_cycle_word (n : Nat) (marks : List Nat) (certificate : UniformPlan n marks)
    (g : SpatialConfiguration) (size : g.positions.length = (molecule n marks).atomCount)
    (s t : RS) (xs ys : List RS) (cis : Bool) (rev : (s::xs).reverse = t::ys)
    (forward : (forwardFrames n marks).mapM (LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?)) =
      some (s::xs)) (face : (axis n).measure (fun i => g.positions[i]?) = some cis) :
    stereoFromRaw? (molecule n marks) g 0 n =
      (if (s::xs).reverse = s::xs then some (.enantiomorphicDoubleBond (if (s == .R) == cis then .seqCis else .seqTrans))
       else if (s::xs).reverse = (s::xs).map RS.swap then none
       else some (.alkene (if (compare (RingAlkeneDonors.pairWord s xs)
         (RingAlkeneDonors.pairWord t ys) == .gt) == cis then .Z else .E))) := by
  let geom : LocalizedGenericMarkedRecalculation.Geometry := fun i => g.positions[i]?
  have right := reversed_frame_readback geom (ringFrames n marks)
  change (forwardFrames n marks).mapM (LocalizedGenericMarkedRecalculation.readback? geom) = some (s::xs) at forward
  change _ = ((forwardFrames n marks).mapM (LocalizedGenericMarkedRecalculation.readback? geom)).map _ at right
  rw [forward] at right
  simp only [Option.map_some,rev] at right
  have law := rejoining_ring_word (axis n) _ _ geom s t xs ys cis rev forward right face
  simpa [stereoFromRaw?,size,certificate.1,certificate.2,plan,geom,face] using law

private def panel : List (Nat × List Nat) :=
  ((List.range' 2 7).map fun k => (2*k,[k])) ++
  ((List.range' 3 8).map fun n => (n,[1,n-1])) ++
  ([5,6,7,8].map fun n => (n,List.range' 1 (n-1)))

private def bondAfterRenumbering (m : RawMolecule) (g : SpatialConfiguration) (n : Nat) :=
  let rev := fun i => m.atomCount-1-i
  let reversed : RawMolecule := {
    atoms := m.atoms.reverse
    bonds := m.bonds.reverse.map fun e => ⟨rev e.target,rev e.source,e.kind⟩ }
  stereoFromRaw? reversed ⟨g.positions.reverse⟩ (rev n) (rev 0)

private def expected (hands : List Bool) : Option StereoOutcome := do
  let s :: _ := hands | none
  let r := hands.reverse
  if r == hands then return .enantiomorphicDoubleBond (if s then .seqTrans else .seqCis)
  if r == hands.map (!·) then none else
    let t ← r.head?
    let like := fun (a : Bool) (xs : List Bool) => xs.map (· == a)
    return .alkene (if compare (like s hands) (like t r) == .gt then .Z else .E)

private def checkOrders (m : RawMolecule) (n : Nat) (marks : List Nat) : IO Unit := do
  let some pair := ringOccurrencePair? m 0 n | throw (IO.userError s!"no occurrence census for {n}/{marks}")
  let row := fun i => [(i+n-1)%n,(i+1)%n,n+3+2*(i-1),n+4+2*(i-1)]
  let swapped := fun i => [(i+1)%n,(i+n-1)%n,n+3+2*(i-1),n+4+2*(i-1)]
  let (x,y) := if pair.first == 1 then (pair.left.orders,pair.right.orders) else (pair.right.orders,pair.left.orders)
  unless x == marks.map row && y == marks.reverse.map swapped do
    throw (IO.userError s!"wrong physical priorities for {n}/{marks}: {x} and {y}")

/-- Join two identical carbon cycles at an exocyclic double bond. The
ring carbons precede the two sets of explicitly written H/D ligands. -/
def coupledMolecule (n : Nat) (marks : List Nat) : RawMolecule := Id.run do
  let mut atoms := List.replicate (2*n) (AtomSpec.aliphatic .C)
  let mut bonds : List RawBond := [⟨0,n,.double⟩]
  for offset in [0,n] do
    bonds := bonds ++ (List.range n).map fun i => ⟨offset+i,offset+(i+1)%n,.single⟩
    for i in List.range' 1 (n-1) do
      let h := atoms.length
      atoms := atoms ++ [{AtomSpec.aliphatic .H with isotope? := if marks.contains i then some 2 else none},.aliphatic .H]
      bonds := bonds ++ [⟨offset+i,h,.single⟩,⟨offset+i,h+1,.single⟩]
  return {atoms := atoms, bonds := bonds}

private def coupledGeometry (n : Nat) (left right : List Nat) : SpatialConfiguration :=
  let l := (geom n left).positions
  let r := (geom n right).positions.map fun p => {p with x := 1-p.x}
  ⟨l.take n ++ r.take n ++ l.drop (n+3) ++ r.drop (n+3)⟩

private def singleChoice (word : List Bool) : Option (Bool × Bool) := do
  match ← expected word with
  | .alkene z => return (z == .Z,false)
  | .enantiomorphicDoubleBond z => return (z == .seqCis,true)
  | _ => none

private def pairedLabel (x y : List Bool) : Option StereoOutcome := do
  let (a,flip) ← singleChoice x
  let (b,flop) ← singleChoice (y.map (!·))
  if flip != flop then return .enantiomorphicDoubleBond (if a == b then .seqCis else .seqTrans)
  return .alkene (if a == b then .Z else .E)

private def coupledAxis : RingAlkeneAuxiliary.Frame := ⟨0,4,1,3,5,7⟩
private def pairedEnd (a b c d : Nat) : RingAlkeneDonors.End := .ordered [[a,b,c,d]] [[b,a,c,d]]
private def coupledPlan : BondPlan := .coupled coupledAxis (pairedEnd 1 3 10 11) (pairedEnd 5 7 16 17)

theorem coupled_four_plan : frames (coupledMolecule 4 [2]) = [coupledAxis] ∧
    ∀ t, bondPlan? (coupledMolecule 4 [2]) [(coupledAxis,t)] 0 4 = some coupledPlan := by
  constructor
  · decide +kernel
  · rintro (_ | ⟨_ | _⟩) <;> decide +kernel

private theorem pairedEnd_read (g : LocalizedGenericMarkedRecalculation.Geometry) (a b c d : Nat) (h : RS)
    (read : LocalizedGenericMarkedRecalculation.readback? g [a,b,c,d] = some h) :
    (pairedEnd a b c d).first? g = some (h == .R) := by
  have back := LocalizedMarkedTerminalGaugeSwap.readback_swap12 g a b c d
  rw [read] at back
  cases h <;> simp [pairedEnd,RingAlkeneDonors.End.first?,List.mapM_cons,back,read] <;> rfl

/-- With one antipodal CHD at each end, Rule 5 exchanges both senior
ring paths on reflection. The actual double-bond descriptor is ordinary
for every defined coordinate table. -/
theorem coupled_four_coordinates (g : SpatialConfiguration)
    (size : g.positions.length = (coupledMolecule 4 [2]).atomCount) (h k : RS) (cis : Bool)
    (left : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [1,3,10,11] = some h)
    (right : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [5,7,16,17] = some k)
    (face : coupledAxis.measure (fun i => g.positions[i]?) = some cis) :
    stereoFromRaw? (coupledMolecule 4 [2]) g 0 4 = some (.alkene (if (h == k) == cis then .Z else .E)) := by
  let geom : LocalizedGenericMarkedRecalculation.Geometry := fun i => g.positions[i]?
  have lm : LocalizedGenericMarkedRecalculation.readback? (LocalizedGenericMarkedRecalculation.mirror geom)
      [1,3,10,11] = some h.swap := by rw [LocalizedGenericMarkedRecalculation.readback_mirror,left]; rfl
  have rm : LocalizedGenericMarkedRecalculation.readback? (LocalizedGenericMarkedRecalculation.mirror geom)
      [5,7,16,17] = some k.swap := by rw [LocalizedGenericMarkedRecalculation.readback_mirror,right]; rfl
  simp only [stereoFromRaw?,size,beq_self_eq_true,guard_true,pure_bind,coupled_four_plan.1,List.map_cons,
    List.map_nil,face,coupled_four_plan.2,coupledPlan,BondPlan.outcome?]
  change RingAlkeneDonors.combine? ((pairedEnd 1 3 10 11).first? geom) ((pairedEnd 5 7 16 17).first? geom)
    ((pairedEnd 1 3 10 11).first? (LocalizedGenericMarkedRecalculation.mirror geom))
    ((pairedEnd 5 7 16 17).first? (LocalizedGenericMarkedRecalculation.mirror geom)) _ = _
  rw [pairedEnd_read _ _ _ _ _ _ left,pairedEnd_read _ _ _ _ _ _ right,
    pairedEnd_read _ _ _ _ _ _ lm,pairedEnd_read _ _ _ _ _ _ rm,face]
  cases h <;> cases k <;> cases cis <;> rfl

private def replayCoupled : IO Unit := do
  let mut tested := 0
  for (n,sites) in [(4,[2]),(5,[1,4]),(6,[1,3,5])] do
    let m := coupledMolecule n sites
    let words := (List.range (2^sites.length)).map fun mask => (List.range sites.length).map mask.testBit
    let negative := fun (word : List Bool) => (sites.zip word).filterMap fun (i,b) => if b then some i else none
    for l in words do
      for r in words do
        let g := coupledGeometry n (negative l) (negative r)
        let label := pairedLabel l r
        unless stereoFromRaw? m g 0 n == label && bondAfterRenumbering m g n == label do
          throw (IO.userError s!"coupled ring {n}/{repr l}/{repr r}, expected {repr label}")
        tested := tested+1
  IO.println s!"{tested} bi(cycloalkylidene) configurations passed in both numberings."

def replay : IO Unit := do
  replayCoupled
  let mut tested := 0
  for (n,marks) in panel do
    let m := molecule n marks
    checkOrders m n marks
    let mut counts := (0,0,0)
    for mask in List.range (2^marks.length) do
      let hands := (List.range marks.length).map mask.testBit
      let down := (marks.zip hands).filterMap fun (v,b) => if b then some v else none
      let g := geom n down
      let label := expected hands
      unless stereoFromRaw? m g 0 n == label && bondAfterRenumbering m g n == label do
        throw (IO.userError s!"ring {n}, donors {marks}, hands {repr hands}: expected {repr label}")
      counts := match label with
        | some (.enantiomorphicDoubleBond _) => (counts.1+1,counts.2)
        | some (.alkene _) => (counts.1,counts.2.1+1,counts.2.2)
        | _ => (counts.1,counts.2.1,counts.2.2+1)
      tested := tested+1
    let k := marks.length
    unless counts.1 == 2^((k+1)/2) && counts.2.2 == (if k%2 == 0 then 2^(k/2) else 0) do
      throw (IO.userError s!"wrong word classes {counts} for {k} donors")
  for n in [4,6,8] do
    let site := n/2
    let m := molecule n [site]
    let d := n+3+2*(site-1)
    let fluorinated := {m with atoms := m.atoms.set d (.aliphatic .F)}
    let g := geom n []
    let flat := {g with positions := g.positions.set d (g.positions.getD (d+1) ⟨0,0,0⟩)}
    for (i,label) in [(1,DoubleBondStereo.Z),(n-1,.E)] do
      let unilateral := molecule n [i]
      unless (ringOccurrencePair? unilateral 0 n).isNone && stereoFromRaw? unilateral g 0 n == some (.alkene label) &&
          stereoFromRaw? unilateral (geom n [i]) 0 n == some (.alkene label) do
        throw (IO.userError s!"earlier isotope priority at ring {n}/{i} did not preempt donor comparison")
    unless stereoFromRaw? (molecule n []) g 0 n == none && stereoFromRaw? m flat 0 n == none &&
        stereoFromRaw? fluorinated g 0 n == some (.enantiomorphicDoubleBond .seqCis) &&
        stereoFromRaw? fluorinated (geom n [site]) 0 n == some (.enantiomorphicDoubleBond .seqTrans) do
      throw (IO.userError s!"failed H/H, planar, or F/H control at ring size {n}")
  IO.println s!"{tested} rejoining-ring geometries passed in both numberings, including all seven-donor hand words."

end RejoiningCycle

assert_kernel_only RejoiningCycle.cyclobutane_plan
assert_kernel_only RejoiningCycle.cyclohexane_three_donor_plan
assert_kernel_only RejoiningCycle.cyclopentane_four_donor_plan
assert_kernel_only RejoiningCycle.public_cycle_word
assert_kernel_only RejoiningCycle.coupled_four_plan
assert_kernel_only RejoiningCycle.coupled_four_coordinates

def main := RejoiningCycle.replay
