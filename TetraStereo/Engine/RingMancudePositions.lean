import TetraStereo.Engine.RingAlkeneSphereAudit
import TetraStereo.Engine.RingDonorGeometry
import TetraStereo.KernelOnly

/-! Rule 1a positions in perfectly matched components and single-vacancy
carbon circuits, as illustrated in Blue Book P-92.1.4.4. -/
namespace TetraStereo.Engine.RingMancudePositions
open OneCenter RawMolecule

/-- Partition the vertex list into adjacent pairs. Each step consumes both
ends of one matching edge. The molecular component uses distinct vertices. -/
inductive Pairable (adj : Nat → Nat → Bool) : List Nat → Prop
  | empty : Pairable adj []
  | pair {a b rest} : b ∈ rest → adj a b = true →
      Pairable adj (rest.erase b) → Pairable adj (a :: rest)

private def pairs? (adj : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _,[] => true
  | 0,_::_ => false
  | f+1,a::rest => rest.any fun b => adj a b && pairs? adj f (rest.erase b)

private theorem pairs_iff (adj) (f : Nat) (vs : List Nat) (bound : vs.length ≤ f) :
    pairs? adj f vs = true ↔ Pairable adj vs := by
  induction f generalizing vs with
  | zero =>
    have : vs = [] := List.length_eq_zero_iff.mp (by omega)
    subst vs
    exact ⟨fun _ => .empty,fun _ => rfl⟩
  | succ f ih =>
    cases vs with
    | nil => exact ⟨fun _ => .empty,fun _ => rfl⟩
    | cons a rest =>
      simp only [pairs?,List.any_eq_true,Bool.and_eq_true]
      have le (b : Nat) : (rest.erase b).length ≤ f := by
        have := List.length_erase_le (a := b) (l := rest)
        simp at bound
        omega
      exact ⟨fun ⟨b,mem,edge,rest⟩ => .pair mem edge ((ih _ (le b)).mp rest),
        fun h => by cases h with
                    | pair mem edge parts => exact ⟨_,mem,edge,(ih _ (le _)).mpr parts⟩⟩

/-- Work from the distinguished atom out. Every feasible edge is listed
once when `others` contains distinct atoms, irrespective of how many
perfect matchings extend it. -/
def positions (adj : Nat → Nat → Bool) (a : Nat) (others : List Nat) : List Nat :=
  others.filter fun b => adj a b && pairs? adj others.length (others.erase b)

theorem position_iff (adj) (a b : Nat) (others : List Nat) :
    b ∈ positions adj a others ↔ b ∈ others ∧ adj a b = true ∧ Pairable adj (others.erase b) := by
  simp [positions,pairs_iff adj others.length _ List.length_erase_le]

theorem positions_nodup (adj) (a : Nat) {others : List Nat} (h : others.Nodup) :
    (positions adj a others).Nodup := h.filter _

/-- Keep edges whose endpoints have identical membership in every supplied
ring system. A matched edge then stays inside each system it touches. -/
def retainedAdj (adj : Nat → Nat → Bool) (blocks : List (List Nat)) (x y : Nat) : Bool :=
  adj x y && blocks.all (fun b => b.contains x == b.contains y)

/-- Possible placements of a single vacancy among distinct component atoms
when each designated subset of the component must be internally matched.
The search stops at the first witness for each site. -/
def retainedVacancySites (adj : Nat → Nat → Bool) (sites : List Nat) (blocks : List (List Nat)) : List Nat :=
  sites.filter fun v => !(blocks.any fun b => b.contains v) &&
    pairs? (retainedAdj adj blocks) sites.length (sites.erase v)

theorem mem_retainedVacancySites (adj sites blocks v) :
    v ∈ retainedVacancySites adj sites blocks ↔ v ∈ sites ∧ (∀ b ∈ blocks, v ∉ b) ∧
      Pairable (retainedAdj adj blocks) (sites.erase v) := by
  simp [retainedVacancySites,pairs_iff _ _ _ List.length_erase_le]

/-- In the n possible placements of a single carbon lone pair on an odd
cycle, a specified site is vacant once and carries a carbon copy n−1 times. -/
def oddLabel (n : Nat) : CIPAtomicLabel := ⟨6*(n-1),n⟩

/-- Paired atoms in an alignment agree in both directions. This also
tests missing bonds, so an extra chord prevents a match. -/
private def consistentPair (src dst : Nat → Nat → Bool) (p q : Nat × Nat) :=
  src p.1 q.1 == dst p.2 q.2 && src q.1 p.1 == dst q.2 p.2

/-- All bijections from the remaining reference vertices onto the supplied
vertices that preserve adjacency and extend the partial alignment. -/
def skeletonOrders (src dst : Nat → Nat → Bool) :
    List Nat → List Nat → List (Nat × Nat) → List (List Nat)
  | [],ys,_ => if ys.isEmpty then [[]] else []
  | x::xs,ys,prior => ys.flatMap fun y =>
    if src x x == dst y y && prior.all (consistentPair src dst (x,y)) then
      (skeletonOrders src dst xs (ys.erase y) ((x,y)::prior)).map (y::·)
    else []

private structure HistoricalSkeleton where
  size : Nat
  edges : List (Nat × Nat)
  retained : List (List Nat)

private def perimeterEdges (n : Nat) := (List.range n).map fun i => (i,(i+1)%n)

/-- Ring systems retained in the three carbon monoanions discussed in CIP
1966, pp. 393–394. Phenalenylide uses the unrestricted vacancy positions. -/
private def historicalSkeletons : List HistoricalSkeleton := [
  ⟨9,perimeterEdges 9 ++ [(0,4)],[[0,4,5,6,7,8]]⟩,
  ⟨13,perimeterEdges 5 ++ [(1,5),(5,6),(6,7),(7,8),(8,2),(3,9),(9,10),(10,11),(11,12),(12,4)],
    [[1,2,5,6,7,8],[3,4,9,10,11,12]]⟩,
  ⟨13,perimeterEdges 12 ++ [(12,0),(12,4),(12,8)],[]⟩]

/-- Return the source-prescribed vacancy sites for a supported skeleton.
Every numbering of a matched reference must yield the same set. The
molecular caller separately verifies element, charge and written valence. -/
def fusedMonoanionSites? (edges : List (Nat × Nat)) (vs : List Nat) : Option (List Nat) := do
  guard vs.Nodup
  let target := containsUndirectedEdge edges
  historicalSkeletons.findSome? fun sk => do
    guard (vs.length == sk.size)
    let ref := List.range sk.size
    let src := containsUndirectedEdge sk.edges
    let maps := skeletonOrders src target ref vs []
    let first :: rest := maps | none
    let eligible := retainedVacancySites src ref sk.retained
    let imageOf (order : List Nat) :=
      let marked := eligible.filterMap (fun i => order[i]?)
      vs.filter marked.contains
    let sites := imageOf first
    guard (!sites.isEmpty && rest.all (fun order => imageOf order == sites))
    return sites

private structure VacancySystem where
  atoms : List Nat
  vacancies : List Nat
  labelAt : Nat → CIPAtomicLabel

/-- Duplicate on a one-vacancy odd circuit. Each neighbor is the double
bond partner in half the nonvacant placements. -/
def oddPartnerLabel (n neighborSum : Nat) : CIPAtomicLabel := ⟨(n/2)*neighborSum,n⟩

private def placementOK (allowNitrogen : Bool) (m : RawMolecule) (adj : Nat → Nat → Bool) (vs vacancies : List Nat) : Bool :=
  vs.all fun a =>
    let vacant := vacancies.contains a
    let ds := vs.countP fun b => adj a b && m.bondOrder a b == 2
    (m.atomAt? a).any (fun spec => (spec.element == .C || (allowNitrogen && spec.element == .N)) &&
      !spec.aromatic && spec.charge == (if vacant then -1 else 0) &&
      m.incidentBondOrderSum a == (if spec.element == .N then 3 else 4) - (if vacant then 1 else 0)) &&
      ds == (if vacant then 0 else 1) && m.incidentDoubleBondCount a == ds

/-- The two junctions are adjacent. Removing them leaves two three-carbon
paths, each joining one neighbor of the first junction to one of the second. -/
private def pentaleneJunctions? (edges : List (Nat × Nat)) (vs : List Nat) : Option (List Nat) := do
  guard (vs.length == 8)
  let adj := containsUndirectedEdge edges
  let degree (a : Nat) := vs.countP (adj a)
  let [a,b] := vs.filter (fun x => degree x == 3) | none
  guard (adj a b && vs.all (fun x => x == a || x == b || degree x == 2))
  let inner := (vs.erase a).erase b
  let innerEdges := edges.filter (fun (x,y) => inner.contains x && inner.contains y)
  let arms := inner.filter (adj a)
  guard (arms.length == 2 && arms.all fun x =>
    let path := (edgeComponent innerEdges (innerEdges.length+1) [x] [x]).eraseDups
    path.length == 3 && path.countP (adj a) == 1 && path.countP (adj b) == 1)
  return [a,b]

private inductive VacancyConvention where
  | simple | pentalene | fused1966 | mancude1966
  deriving BEq

private def vacancySystems (m : RawMolecule) (edges : List (Nat × Nat)) (mode : VacancyConvention := .simple) :
    List VacancySystem :=
  m.atoms.zipIdx.filterMap fun (spec,v) => do
    guard ((spec.element == .C || (mode == .mancude1966 && spec.element == .N)) && spec.charge == -1)
    let vs := (edgeComponent edges (edges.length+1) [v] [v]).eraseDups
    let adj := containsUndirectedEdge edges
    if 3 ≤ vs.length && vs.length % 2 == 1 then
      let nitrogens := vs.countP fun a => (m.atomAt? a).any (fun spec => spec.element == .N)
      if nitrogens > 0 then
        guard (mode == .mancude1966 && vs.length == 5 && nitrogens ≤ 2 &&
          vs.all (fun a => vs.countP (adj a) == 2) && placementOK true m adj vs [v])
        return ⟨vs,[v],fun a => oddPartnerLabel vs.length (((vs.filter (adj a)).map m.atomZAt).sum)⟩
      guard (placementOK false m adj vs [v])
      if vs.all (fun a => vs.countP (adj a) == 2) then
        return ⟨vs,[v],fun _ => oddLabel vs.length⟩
      guard (mode == .fused1966 || mode == .mancude1966)
      let allowed ← fusedMonoanionSites? edges vs
      return ⟨vs,[v],fun a => if allowed.contains a then oddLabel allowed.length else ⟨6,1⟩⟩
    guard (mode != .simple)
    let vacancies := vs.filter fun a => (m.atomAt? a).any fun spec => spec.charge == -1
    guard (vacancies.length == 2 && vacancies.all (v ≤ ·) && placementOK false m adj vs vacancies)
    let junctions ← pentaleneJunctions? edges vs
    return ⟨vs,vacancies,fun a => if junctions.contains a then ⟨18,5⟩ else oddLabel 5⟩

private def labelWith? (m : RawMolecule) (allEdges : List (Nat × Nat)) (systems : List VacancySystem)
    (a b : Nat) : Option CIPAtomicLabel := do
  guard (a < m.atomCount && b < m.atomCount && m.bondOrder a b ≥ 2)
  unless containsUndirectedEdge allEdges a b do return ⟨m.atomZAt b,1⟩
  if let some c := systems.find? (fun c => c.atoms.contains a) then return c.labelAt a
  let vs := (edgeComponent allEdges (allEdges.length+1) [a] [a]).eraseDups
  let adj := containsUndirectedEdge allEdges
  guard (vs.all fun v => (vs.countP fun w => adj v w && m.bondOrder v w == 2) == 1)
  let ps := positions adj a (vs.erase a)
  guard (ps.contains b)
  return ⟨(ps.map m.atomZAt).sum,ps.length⟩

/-- A written π duplicate on an isolated edge, a perfectly matched
component, or a simple odd carbon circuit with one written carbanion. -/
def label? (m : RawMolecule) (a b : Nat) : Option CIPAtomicLabel :=
  let edges := m.localizedMancudeEdges
  labelWith? m edges (vacancySystems m edges) a b

private def armWith? (m : RawMolecule) (edges : List (Nat × Nat)) (systems : List VacancySystem)
    (history : List Nat) (a : Nat) : Option RingRationalLigand.Table := do
  let n ← RingChemicalPriority.occurrence? m (history ++ [a])
  let unknownVacancies := m.atoms.zipIdx.filterMap fun (spec,i) =>
    if spec.charge < 0 && m.incidentDoubleBondCount i == 0 && edges.any (fun e => e.1 == i || e.2 == i) &&
        !systems.any (fun c => c.vacancies.contains i) then some i else none
  let read (u : CanonicalBranchNode) : Option ℚ := do
    guard (Rule1bRepresentedProfileFidelity.representedRule1bObservation u).isSome
    guard (u.forcedLeaf || !unknownVacancies.contains u.atom)
    match u.provenance with
    | .multipleBondDuplicate _ => return canonicalLabelValue (← labelWith? m edges systems u.parent u.atom)
    | _ => return canonicalLabelValue (← m.canonicalRule1aLabelAuthoritative? u)
  let extra (u : CanonicalBranchNode) : List RingRationalLigand.Table :=
    if u.forcedLeaf then [] else
      match systems.find? (fun c => c.vacancies.contains u.atom) with
      | some c => [[[([],canonicalLabelValue (c.labelAt u.atom))]]]
      | none => []
  RingCompleteAtomicRows.rowsAugmented? m read extra (m.atomCount+1) n

/-- Complete addressed rows. A real carbon drawn with the lone pair in
a supported odd circuit receives the same terminal copy as the other sites. -/
def arm? (m : RawMolecule) (history : List Nat) (a : Nat) : Option RingRationalLigand.Table :=
  let edges := m.localizedMancudeEdges
  armWith? m edges (vacancySystems m edges) history a

private def compareUsing? (mode : VacancyConvention) (m : RawMolecule) (history : List Nat) (a b : Nat) :
    Option RingAlkeneSphereAudit.Decision := do
  let edges := m.localizedMancudeEdges
  let arm := armWith? m edges (vacancySystems m edges mode) history
  return RingAlkeneSphereAudit.scan (← arm a) (← arm b)

def compareArms? := compareUsing? .simple

/-- Include the explicitly additive pentalene-diide convention of CIP 1966. -/
def historicalArms? := compareUsing? .pentalene

def fused1966Arms? := compareUsing? .fused1966

def mancude1966Arms? := compareUsing? .mancude1966

/-- Local vacancy-system duplicate for an actual carbon or nitrogen in
a supported component, including the atom drawn with the lone pair. -/
def vacancyLabel1966? (m : RawMolecule) (a : Nat) : Option CIPAtomicLabel := do
  let sys ← (vacancySystems m m.localizedMancudeEdges .mancude1966).find? (fun sys => sys.atoms.contains a)
  return sys.labelAt a

private def completeInput (mode : VacancyConvention) (m : RawMolecule) (systems : List VacancySystem) : Bool :=
  m.atoms.zipIdx.all (fun (a,i) => !a.aromatic && a.explicitHydrogens == 0 &&
    (if (a.element == .C || (mode == .mancude1966 && a.element == .N)) && a.charge == -1 then
      systems.any (fun c => c.vacancies.contains i)
     else m.implicitHydrogensAt? i == some 0)) &&
    m.bonds.all (fun b => b.kind == .single || b.kind == .double || b.kind == .triple)

/-- Strict Rule 1a priority order for the four written single bonds of a
neutral tetrahedral carbon. Later-rule ties have no strict order here. -/
private def priorityUsing? (mode : VacancyConvention) (m : RawMolecule) (center : Nat) : Option (List Nat) := do
  guard (m.stereochemicalAdmissible? && (m.atomAt? center).any (fun a => a.element == .C && a.charge == 0))
  let edges := m.localizedMancudeEdges
  let systems := vacancySystems m edges mode
  guard (completeInput mode m systems)
  let ns := m.writtenNeighbors center
  guard (ns.length == 4 && ns.all (fun a => m.bondOrder center a == 1))
  let arm := armWith? m edges systems [center]
  let ranks ← ns.mapM fun a => do return (a,← arm a)
  let sorted := ranks.mergeSort fun a b => (RingRationalLigand.compareTable a.2 b.2).isGE
  guard ((sorted.zip sorted.tail).all fun (a,b) => RingRationalLigand.compareTable a.2 b.2 == .gt)
  return sorted.map Prod.fst

def priorityOrder? := priorityUsing? .simple

private def tetrahedralUsing? (mode : VacancyConvention) (m : RawMolecule) (g : SpatialConfiguration) (center : Nat) : Option RS := do
  guard (g.positions.length == m.atomCount)
  RingDonorGeometry.stableHand? m (fun i => g.positions[i]?) 0 (← priorityUsing? mode m center)

def tetrahedral? := tetrahedralUsing? .simple

/-- Strict R/S including the CIP 1966 pentalene-diide convention. -/
def historicalTetrahedral? := tetrahedralUsing? .pentalene

def fused1966Tetrahedral? := tetrahedralUsing? .fused1966

def mancude1966Tetrahedral? := tetrahedralUsing? .mancude1966

open private side? pairing? aligned from TetraStereo.Engine.RingMonoalkeneReport

private structure PlanarEnd where
  first : Nat
  second : Option Nat
  fresh : Bool
  entered : Bool

/-- Completing a nitrogen end with any opposite transverse ray gives the
same pairing, including zero and inconsistent side products. -/
theorem right_lone_pair_scale (a b k : ℚ) (pos : 0 < k) :
    pairing? a (-k*a) b (-k*b) = pairing? a (-a) b (-b) := by
  simp [pairing?,aligned,neg_mul,mul_pos_iff_of_pos_left pos,mul_neg_iff,pos,not_lt_of_gt pos]

theorem left_lone_pair_scale (a b k : ℚ) (pos : 0 < k) :
    pairing? a b (-k*a) (-k*b) = pairing? a b (-a) (-b) := by
  simp [pairing?,aligned,neg_mul,mul_pos_iff_of_pos_left pos,mul_neg_iff,pos,not_lt_of_gt pos]

private def planarPair? (g : SpatialConfiguration) (p q : Nat) (l r : PlanarEnd) : Option Bool := do
  let side := side? (fun i => g.positions[i]?) p q
  let x ← side l.first r.first
  match l.second,r.second with
  | some b,some d => pairing? x (← side l.first d) (← side b r.first) (← side b d)
  | some b,none =>
    let y ← side b r.first
    pairing? x (-x) y (-y)
  | none,some d =>
    let t ← side l.first d
    pairing? x t (-x) (-t)
  | none,none => pairing? x (-x) (-x) x

/-- Rank written carbon ligands and the real-ligand/lone-pair sides of neutral
nitrogen. Every comparison uses the same physical coordinate frame. -/
private def planarReadings? (checkReturn allowNitrogen : Bool) (m : RawMolecule) (g : SpatialConfiguration)
    (p q : Nat) : Option RingEndocyclicClosure.Alternatives := do
  guard (g.positions.length == m.atomCount && m.stereochemicalAdmissible? && m.bondOrder p q == 2)
  let edges := m.localizedMancudeEdges
  guard (!containsUndirectedEdge edges p q)
  let systems := vacancySystems m edges .mancude1966
  guard (completeInput .mancude1966 m systems)
  let rank (u v : Nat) : Option PlanarEnd := do
    let spec ← m.atomAt? u
    guard (spec.charge == 0)
    let ns := (m.writtenNeighbors u).erase v
    guard (ns.all (fun a => m.bondOrder u a == 1))
    if allowNitrogen && spec.element == .N then
      let [a] := ns | none
      guard (m.doubleBondEndpointHasLonePairSide u v && m.atomZAt a > 0)
      return ⟨a,none,true,true⟩
    guard (spec.element == .C)
    let [a,b] := ns | none
    let senior (history : List Nat) := do
      let arm := armWith? m edges systems history
      RingAlkeneSphereAudit.strict? (RingAlkeneSphereAudit.scan (← arm a) (← arm b))
    let fresh ← senior [u]
    let entered ← if checkReturn then senior [v,u] else some fresh
    return ⟨a,some b,fresh,entered⟩
  let l ← rank p q
  let r ← rank q p
  let cis ← planarPair? g p q l r
  return (RingAlkeneConfiguration.Ranks.mk l.fresh l.entered r.fresh r.entered).readings cis

/-- E/Z at a neutral C=C whose removal separates its endpoints. -/
def mancude1966Alkene? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option AlkeneEZ := do
  let p := min i j
  let q := max i j
  guard (RingAxisCut.partition? m p q).isSome
  return (← planarReadings? false false m g p q).independent

/-- Strict Rule 1a E/Z for all four fresh/entered pairs, including endocyclic C=C
outside localized mancude components. In the two mixed fields the fresh root
is the smaller and larger input atom index, respectively. -/
def mancude1966AlkeneReadings? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :=
  planarReadings? true false m g (min i j) (max i j)

/-- Four strict Rule 1a readings for a fixed neutral C=C, C=N or N=N axis. -/
def mancude1966PlanarReadings? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :=
  planarReadings? true true m g (min i j) (max i j)

theorem mancude1966PlanarReadings_swap (m g i j) :
    mancude1966PlanarReadings? m g i j = mancude1966PlanarReadings? m g j i := by
  unfold mancude1966PlanarReadings?
  rw [Nat.min_comm i j,Nat.max_comm i j]

/-- A descriptor shared by all four independent endpoint-history choices. -/
def rootInvariantAlkene? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option AlkeneEZ := do
  let a ← mancude1966AlkeneReadings? m g i j
  guard (a.independent == a.bothEntered && a.independent == a.firstRoot && a.independent == a.secondRoot)
  return a.independent

theorem rootInvariantAlkene_iff (m g i j d) :
    rootInvariantAlkene? m g i j = some d ↔
      mancude1966AlkeneReadings? m g i j = some ⟨d,d,d,d⟩ := by
  unfold rootInvariantAlkene?
  cases h : mancude1966AlkeneReadings? m g i j with
  | none => simp
  | some a =>
    rcases a with ⟨w,x,y,z⟩
    cases w <;> cases x <;> cases y <;> cases z <;> cases d <;> decide

theorem mancude1966Alkene_swap (m g i j) :
    mancude1966Alkene? m g i j = mancude1966Alkene? m g j i := by
  unfold mancude1966Alkene?
  rw [Nat.min_comm i j,Nat.max_comm i j]

theorem mancude1966AlkeneReadings_swap (m g i j) :
    mancude1966AlkeneReadings? m g i j = mancude1966AlkeneReadings? m g j i := by
  unfold mancude1966AlkeneReadings?
  rw [Nat.min_comm i j,Nat.max_comm i j]

end TetraStereo.Engine.RingMancudePositions
assert_kernel_only TetraStereo.Engine.RingMancudePositions.position_iff
assert_kernel_only TetraStereo.Engine.RingMancudePositions.positions_nodup
assert_kernel_only TetraStereo.Engine.RingMancudePositions.mem_retainedVacancySites
assert_kernel_only TetraStereo.Engine.RingMancudePositions.mancude1966Alkene_swap
assert_kernel_only TetraStereo.Engine.RingMancudePositions.mancude1966AlkeneReadings_swap
assert_kernel_only TetraStereo.Engine.RingMancudePositions.rootInvariantAlkene_iff
assert_kernel_only TetraStereo.Engine.RingMancudePositions.mancude1966PlanarReadings_swap
assert_kernel_only TetraStereo.Engine.RingMancudePositions.right_lone_pair_scale
assert_kernel_only TetraStereo.Engine.RingMancudePositions.left_lone_pair_scale
