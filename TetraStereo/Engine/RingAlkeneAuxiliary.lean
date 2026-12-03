import TetraStereo.Engine.RingCorePolicyChange
import TetraStereo.Engine.RingCoreCopies
import TetraStereo.OneCenter.CIPObservedPlanarSpatialConformance
import TetraStereo.OneCenter.P91DescriptorSyntax
import TetraStereo.Engine.RingAlkeneDonors

/-! Occurrence-relative Rule 3 for isolated C=C bonds on fully written C/H
graphs. Both references for a remote bond are ranked on the actual occurrence
tree rooted at the target end. Coordinates supply every auxiliary geometry. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingAlkeneAuxiliary
open OneCenter
open RawMolecule (CanonicalBranchNode CanonicalSourceTree CanonicalSourceForest CanonicalRule3Key
  CanonicalRule3Observation)
open RingEndocyclicCoreCut (Tree)
open RingMonoalkeneReport.Exocyclic (cisArm?)
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open LocalizedGenericMarkedRecalculation (Geometry)

/-- Read one value per actual double edge below an exterior arm. The
enumeration only tests edge order and real occurrence provenance. It has
no special case that skips the selected alkene or its endpoints. -/
def readEdges {α : Type} (m : RawMolecule) (read : Nat → Nat → α) :
    Nat → CanonicalBranchNode → List α
  | 0,_ => []
  | d+1,n => (m.canonicalChildren n).flatMap fun c =>
    if c.forcedLeaf then [] else
      (if m.bondOrder n.atom c.atom == 2 then [read n.atom c.atom] else []) ++ readEdges m read d c

/-- Even changing the observations of *every* bond incident on the root
has no effect inside an exterior arm, at any depth on any raw graph. A
return to the opposite carbon remains real, but a return to the root is
terminal. This is about edge-addressed observations, not atom-wide labels. -/
theorem readEdges_independent {α : Type} (m : RawMolecule) (p : Nat)
    (f g : Nat → Nat → α) (agree : ∀ u v, u ≠ p → v ≠ p → f u v = g u v)
    (d : Nat) (n : CanonicalBranchNode) (seen : p ∈ n.history) (away : n.atom ≠ p) :
    readEdges m f d n = readEdges m g d n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [readEdges]
    apply List.flatMap_congr
    intro c hc
    cases leaf : c.forcedLeaf with
    | true => rfl
    | false =>
      have real : c.provenance = .realAtom := by
        cases c with
        | mk a b h tag => cases tag <;> simp_all [CanonicalBranchNode.forcedLeaf]
      have fresh := (m.canonicalChildren_real_data n c hc real).2
      have other : c.atom ≠ p := fun eq => fresh (eq ▸ seen)
      have keep : p ∈ c.history := by rw [m.canonicalChildren_history n c hc]; simp [seen]
      simp only [Bool.false_eq_true,if_false,agree _ _ away other,ih c keep other]

theorem exterior_readEdges {α : Type} (m : RawMolecule) (p a d : Nat) (exterior : a ≠ p)
    (f g : Nat → Nat → α) (agree : ∀ u v, u ≠ p → v ≠ p → f u v = g u v) :
    readEdges m f d (RawMolecule.canonicalRoot p a) = readEdges m g d (RawMolecule.canonicalRoot p a) :=
  readEdges_independent m p f g agree d _ (by simp [RawMolecule.canonicalRoot]) exterior

private def source (t : CanonicalSourceTree) := match t with | .node n _ => n
private def children (t : CanonicalSourceTree) := match t with | .node _ cs => cs.toList

mutual
  private def forwardTree : CanonicalSourceTree → Tree
    | .node n cs => .node n.atom (forwardForest cs)
  private def forwardForest : CanonicalSourceForest → List Tree
    | .nil => []
    | .cons t ts => forwardTree t :: forwardForest ts
end

private def exterior? (m : RawMolecule) (v w : Nat) : Option (Nat × Nat) := do
  let [a,b] := (m.writtenNeighbors v).erase w | none
  return (a,b)

/-- A physical frame specifies the reference order on each side; its bit
says whether the two first references are cis in the four-ray measurement. -/
structure Frame where
  p : Nat
  q : Nat
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

def Frame.measure (f : Frame) (g : Geometry) := cisArm? g f.p f.q f.a f.b f.x f.y
private def Frame.row (f : Frame) : Frame := {f with a := f.b,b := f.a}
private def Frame.col (f : Frame) : Frame := {f with x := f.y,y := f.x}
private def Frame.rev (f : Frame) : Frame := ⟨f.q,f.p,f.x,f.y,f.a,f.b⟩

private def Frame.orientations (f : Frame) := [f,f.row,f.col,f.row.col,f.rev,f.row.rev,f.col.rev,f.row.col.rev]

private def Frame.expand (f : Frame) (v : Option Bool) : List (Frame × Option Bool) :=
  let w := v.map Bool.not
  [(f,v),(f.row,w),(f.col,w),(f.row.col,v),(f.rev,v),(f.row.rev,w),(f.col.rev,w),(f.row.col.rev,v)]

/-- Reading the geometry once gives exactly the four-ray measurement in all
eight orientations, including a refusal in every orientation at degeneracy. -/
theorem Frame.expand_measure (f : Frame) (g : Geometry) :
    f.expand (f.measure g) = f.orientations.map fun u => (u,u.measure g) := by
  obtain ⟨p,q,a,b,x,y⟩ := f
  simp only [Frame.expand,Frame.orientations,List.map_cons,List.map_nil,Frame.row,Frame.col,
    Frame.rev,Frame.measure,RingMonoalkeneReport.Exocyclic.cis_transpose]
  rw [RingMonoalkeneReport.Exocyclic.cis_rows g p q a b x y,
    RingMonoalkeneReport.Exocyclic.cis_exchange g p q a b x y,
    RingMonoalkeneReport.Exocyclic.cis_exchange g p q b a x y,
    RingMonoalkeneReport.Exocyclic.cis_rows g p q a b x y]
  cases cisArm? g p q a b x y with
  | none => rfl
  | some v => cases v <;> rfl

abbrev Readings := List (Frame × Option Bool)

/-- One physical frame per isolated written alkene, in bond-table order. -/
def frames (m : RawMolecule) : List Frame := m.bonds.filterMap fun edge => do
  guard (edge.kind == .double)
  let (a,b) ← exterior? m edge.source edge.target
  let (x,y) ← exterior? m edge.target edge.source
  return ⟨edge.source,edge.target,a,b,x,y⟩

private def lookup (bits : Readings) (f : Frame) : Option Bool := (bits.lookup f).join

structure Rank where
  senior : Nat
  junior : Nat
  /-- First strict Rule 3 sphere, numbered from the endpoint. -/
  rule3Sphere : Option Nat
  deriving DecidableEq, Repr

private def strict? (a b : Nat) (sphere : Option Nat) : Ordering → Option Rank
  | .gt => some ⟨a,b,sphere⟩
  | .lt => some ⟨b,a,sphere⟩
  | .eq => none

/-- Only use opposing observed geometries at corresponding positions.
An absent observation at the first difference supplies no priority. -/
private def pairedDifference? : List RawMolecule.CanonicalNatEntry →
    List RawMolecule.CanonicalNatEntry → Option Ordering
  | (i,x)::xs,(j,y)::ys =>
    if i != j then none else if x == y then pairedDifference? xs ys else some (compare x y)
  | _,_ => none

theorem pairedDifference_sound (xs ys : List RawMolecule.CanonicalNatEntry) (o : Ordering)
    (h : pairedDifference? xs ys = some o) : RawMolecule.compareSparseCanonicalLayer compare xs ys = o := by
  induction xs generalizing ys with
  | nil => simp [pairedDifference?] at h
  | cons a xs ih =>
    cases ys with
    | nil => simp [pairedDifference?] at h
    | cons b ys =>
      obtain ⟨i,x⟩ := a
      obtain ⟨j,y⟩ := b
      by_cases addr : i = j
      · subst j
        simp only [RawMolecule.compareSparseCanonicalLayer,List.compareLex,
          RawMolecule.compareSparseCanonicalEntry_samePath]
        by_cases same : x = y
        · subst y
          simpa using ih ys (by simpa [pairedDifference?] using h)
        · have cmp : compare x y ≠ .eq := by simpa using same
          simp [pairedDifference?,same] at h
          cases e : compare x y <;> simp_all
      · simp [pairedDifference?,addr] at h

/-- Cut one occurrence edge and retain the component on the side of its
original parent. Provenance and original histories survive every reorientation. -/
private def cut (t child : CanonicalSourceTree) (back : Option CanonicalSourceTree) :
    CanonicalSourceTree :=
  .node (source t) (.ofList (back.toList ++ (children t).erase child))

/-- The represented occurrence of a duplicate keeps its construction-root
sphere. Real nodes contribute their sphere in the comparison being performed,
which is equal for real atoms at corresponding positions. -/
private def remoteDistance (depth : Nat) (n : CanonicalBranchNode) : Option Nat :=
  if n.forcedLeaf then representedRule1bObservation n else some depth

private abbrev EdgeReader := Nat → CanonicalSourceTree → CanonicalSourceTree →
  Option (Option CanonicalRule3Observation)

/-- Compile a directed component, passing both cut components to the edge
reader. Walking back towards the original root is allowed. At fuel exhaustion
the result is unknown, including for constitutional comparisons. -/
private def component? (m : RawMolecule) (distance : Nat → CanonicalBranchNode → Option Nat)
    (edge : EdgeReader) : Nat → Nat → CanonicalSourceTree → CanonicalSourceTree →
    Option CanonicalRule3Observation → Option CanonicalRule3Key
  | 0,_,_,_,_ => none
  | d+1,depth,back,t,obs => do
    let keys ← (children t).mapM fun child => do
      let near := cut t child (some back)
      let value ← edge (source back).atom near child
      component? m distance edge d (depth+1) near child value
    let k ← m.canonicalRootKeyAuthoritativeWithRule1b? (distance depth) (source t) true
    return RawMolecule.assembleCanonicalRule3Key k obs (RawMolecule.sortCanonicalRule3Keys keys)

private def side? (t : CanonicalSourceTree) (a : Nat) : Option CanonicalSourceTree := do
  let [arm] := (children t).filter (fun c => (source c).atom == a) | none
  return arm

private def firstPaired? (x y : List (List RawMolecule.CanonicalNatEntry)) : Option (Nat × Ordering) := do
  let cmp := RawMolecule.compareSparseCanonicalLayers compare
  let d ← (List.range (max x.length y.length)).find? fun i =>
    cmp (x.take (i+1)) (y.take (i+1)) != .eq
  let o ← pairedDifference? (x.getD d []) (y.getD d [])
  guard (o == cmp x y)
  return (d+1,o)

private def pairedOrder? (x y : CanonicalRule3Key) := firstPaired? x.rule3 y.rule3

private def orderSides (a b : Nat) : Ordering → Option (Nat × Nat)
  | .lt => some (b,a)
  | .gt => some (a,b)
  | .eq => none

private def reference? (m : RawMolecule) (edge : EdgeReader) (side opposite : CanonicalSourceTree) :
    Option (Nat × Nat) := do
  let (a,b) ← exterior? m (source side).atom (source opposite).atom
  let x ← side? side a
  let y ← side? side b
  let limit := 2*m.atomCount+3
  let layers := RingAlkeneLocality.atomicLayers m limit
  let atomic := RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
    (layers (forwardTree x)) (layers (forwardTree y))
  if atomic != .eq then return ← orderSides a b atomic
  let key := fun observe arm =>
    component? m remoteDistance observe limit 1 (cut side arm (some opposite)) arm none
  let constitution : EdgeReader := fun _ _ _ => some none
  let kx := (← key constitution x).constitutional
  let ky := (← key constitution y).constitutional
  -- Only compare like occurrence kinds at corresponding constitutional slots.
  -- In particular a real atom's comparison sphere cannot outrank a duplicate
  -- solely by comparing it to a distance measured from a different focus.
  let roles := fun (k : RawMolecule.CanonicalBranchKey) => k.sourceNodes.map fun layer =>
    layer.map fun (addr,n) => (addr,match n.provenance with
      | .realAtom => 0 | .ringDuplicate _ => 1 | .multipleBondDuplicate _ => 2 | .phantom _ => 3)
  guard (roles kx == roles ky)
  let lower := RawMolecule.compareCanonicalBranchKeys kx ky
  if lower != .eq then return ← orderSides a b lower
  let (_,o) ← pairedOrder? (← key edge x) (← key edge y)
  orderSides a b o

/-- Resolve nested reference dependencies in the same finite occurrence tree.
Each step adds a physical bond to the active chain. A repeated dependency
refuses. Non-source edges have no observation and require no geometry. -/
private def observer (m : RawMolecule) (read : Frame → Option Bool) (center : Nat) :
    Nat → List (Nat × Nat) → EdgeReader
  | fuel,active,entry,near,far => do
    let n := source near
    let f := source far
    if n.forcedLeaf || f.forcedLeaf || m.bondOrder n.atom f.atom != 2 then return none
    guard (n.atom != center && f.atom != center)
    let bond := (min n.atom f.atom,max n.atom f.atom)
    guard (!active.contains bond)
    match fuel with
    | 0 => none
    | d+1 =>
      let next := observer m read center d (bond::active)
      let (a,b) ← reference? m next near far
      let (x,y) ← reference? m next far near
      let cis ← read ⟨n.atom,f.atom,a,b,x,y⟩
      return some ⟨bond,n.atom,f.atom,some entry,if cis then .seqcis else .seqtrans⟩

/-- Geometry belonging to an active dependency, or incident on the original
focus, cannot affect any newly resolved observation anywhere in the recursion.
This applies to both incoming and outgoing components after reorientation. -/
private theorem observer_independent (m : RawMolecule) (f g : Frame → Option Bool)
    (p fuel : Nat) (active : List (Nat × Nat))
    (h : ∀ v : Frame, v.p ≠ p → v.q ≠ p → (min v.p v.q,max v.p v.q) ∉ active → f v = g v) :
    observer m f p fuel active = observer m g p fuel active := by
  induction fuel generalizing active with
  | zero =>
    funext entry near far
    simp only [observer]
  | succ d ih =>
    funext entry near far
    let n := source near
    let t := source far
    let bond := (min n.atom t.atom,max n.atom t.atom)
    have step := ih (bond::active) (fun v hn ht free => h v hn ht (fun mem => free (List.mem_cons_of_mem _ mem)))
    by_cases hn : n.atom = p
    · dsimp only [n] at hn
      simp [observer,hn]
    by_cases ht : t.atom = p
    · dsimp only [t] at ht
      simp [observer,ht]
    by_cases cycle : bond ∈ active
    · simp [observer,bond,n,t] at cycle ⊢
      simp [cycle]
    have same (a b x y : Nat) : f ⟨n.atom,t.atom,a,b,x,y⟩ = g ⟨n.atom,t.atom,a,b,x,y⟩ :=
      h _ hn ht cycle
    dsimp only [bond,n,t] at step same
    simp only [observer,step,same]

private def armWithEdge? (m : RawMolecule) (edge : EdgeReader) (a : Nat) (root : CanonicalSourceTree) := do
  let [t] := (children root).filter (fun t => (source t).atom == a && !(source t).forcedLeaf) | none
  component? m (fun _ => representedRule1bObservation) edge (m.atomCount+2) 1 (cut root t none) t none

private def rootedKey? (m : RawMolecule) (read : Frame → Option Bool) (c a : Nat)
    (root : CanonicalSourceTree) :=
  armWithEdge? m (observer m read c (frames m).length []) a root

/-- Constitutional ties reach Rule 3 only after both complete arm keys
have tied through represented Rule 1b and Rule 2. A shared remote bond
may give different observations in the two occurrences. -/
def endPriority? (m : RawMolecule) (read : Frame → Option Bool) (center partner : Nat) : Option Rank := do
  let (a,b) ← exterior? m center partner
  let ka ← RingMonoalkeneReport.key? m center a
  let kb ← RingMonoalkeneReport.key? m center b
  let constitutional := RawMolecule.compareCanonicalBranchKeys ka kb
  if constitutional != .eq then return ← strict? a b none constitutional
  let k ← m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation
    (m.atomCount+2) (canonicalCenterRoot center)
  guard k.complete
  let root ← k.sourceTree?
  let x ← rootedKey? m read center a root
  let y ← rootedKey? m read center b root
  let (sphere,o) ← pairedOrder? x y
  strict? a b (some sphere) o

/-- Agreement on the physical geometry of every bond away from an endpoint. -/
def AgreeAway (p : Nat) (read other : Frame → Option Bool) : Prop :=
  ∀ f, f.p ≠ p → f.q ≠ p → read f = other f

/-- Noninterference for the actual evaluator, including sibling re-sorting,
all constitutional ties, first deciding sphere, and refusals. No hypothesized
descriptor or geometry on the target bond can change either ligand order. -/
theorem endPriority_independent (m : RawMolecule) (p q : Nat) (f g : Frame → Option Bool)
    (h : AgreeAway p f g) : endPriority? m f p q = endPriority? m g p q := by
  have same := observer_independent m f g p (frames m).length [] (fun v hn ht _ => h v hn ht)
  simp only [endPriority?,rootedKey?,same]

theorem changing_target (m : RawMolecule) (p q : Nat) (read replacement : Frame → Option Bool) :
    endPriority? m (fun f => if (f.p = p ∧ f.q = q) ∨ (f.p = q ∧ f.q = p)
      then replacement f else read f) p q = endPriority? m read p q := by
  apply endPriority_independent
  intro f hp hq
  simp [hp,hq]

structure Report where
  left : Rank
  right : Rank
  ez : AlkeneEZ
  deriving DecidableEq, Repr

/-- Evaluate a stereochemical configuration specified by unranked physical
side pairings. No final or auxiliary E/Z label is supplied. -/
def fromReadings? (m : RawMolecule) (readings : Readings) (i j : Nat) : Option Report := do
  let p := min i j
  let q := max i j
  guard (RingAlkeneConfiguration.supported m && m.atoms.all (fun a => a.element == .C || a.element == .H) &&
    m.bondOrder p q == 2 && readings.map Prod.fst == frames m)
  let bits := readings.flatMap fun (f,v) => f.expand v
  let l ← endPriority? m (lookup bits) p q
  let r ← endPriority? m (lookup bits) q p
  let cis ← lookup bits ⟨p,q,l.senior,l.junior,r.senior,r.junior⟩
  return ⟨l,r,if cis then .Z else .E⟩

/-- Reads one isolated alkene on a valence-complete neutral C/H graph,
including multiply bridged rings. Every required source must resolve. -/
def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option Report := do
  guard (g.positions.length == m.atomCount)
  fromReadings? m ((frames m).map fun f => (f,f.measure fun v => g.positions[v]?)) i j

/-- A constitutionally ordered tetrahedral frame in each occurrence of a
shared carbon. The first alkene ray lies in the arm yielding `firstOrder`. -/
structure SharedHandFrame where
  rays : Frame
  donor : Nat
  sphere : Nat
  firstOrder : List Nat
  secondOrder : List Nat
  deriving DecidableEq, Repr

private def tetraCandidate (m : RawMolecule) (n : CanonicalBranchNode) : Bool :=
  !n.forcedLeaf && m.atomZAt n.atom == 6 &&
    (m.writtenNeighbors n.atom).length == 4 &&
    ((m.writtenNeighbors n.atom).filter fun v => m.atomZAt v == 1).length ≤ 1

/-- Follow a real history through the original occurrence tree. The back
component includes every sibling at each step, including terminal copies. -/
private def incidentAt? : List Nat → Option CanonicalSourceTree → CanonicalSourceTree →
    Option (List CanonicalSourceTree)
  | [],back,t => some (back.toList ++ children t)
  | a::rest,back,t => do
    let [c] := (children t).filter (fun c => !(source c).forcedLeaf && (source c).atom == a) | none
    incidentAt? rest (some (cut t c back)) c

/-- In the auxiliary return path, traverse the internal edge of the planar
core once. Suppress just its two parallel pi copies on this real edge.
An occurrence reached through an exterior ligand keeps its closure copies. -/
private def donorRoot (m : RawMolecule) (root : CanonicalSourceTree) : CanonicalSourceTree :=
  let p := (source root).atom
  let direct := fun a b => (a == p || b == p) && m.bondOrder a b == 2
  RingCoreCopies.project direct direct root

private def tetraOrderIn? (m : RawMolecule) (root : CanonicalSourceTree) (n : CanonicalBranchNode) :
    Option (List Nat) := do
  let sides ← incidentAt? n.history.reverse.tail none root
  let layers := RingAlkeneLocality.atomicLayers m (2*m.atomCount+3)
  let cmp := RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
  let ranked := sortDescBy (fun a b => cmp a.2 b.2 != .lt)
    (sides.map fun side => ((source side).atom,layers (forwardTree side)))
  let [a,b,c,d] := ranked | none
  guard (cmp a.2 b.2 == .gt && cmp b.2 c.2 == .gt && cmp c.2 d.2 == .gt)
  return [a.1,b.1,c.1,d.1]

private def tetraOrder? (m : RawMolecule) (root : CanonicalSourceTree) (n : CanonicalBranchNode) :=
  tetraOrderIn? m (donorRoot m root) n

private def comparisonRoot? (m : RawMolecule) (p : Nat) : Option CanonicalSourceTree := do
  let k ← m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation
    (m.atomCount+2) (canonicalCenterRoot p)
  guard k.complete
  k.sourceTree?

private def coreTree? (m : RawMolecule) (root : Nat) (core : RingCoreCopies.Edges) := do
  guard (root < m.atomCount && m.stereochemicalAdmissible? &&
    core.all fun (a,b) => m.bondOrder a b > 0)
  let reach := fun (seen : List Nat) => (seen ++ core.flatMap fun (a,b) =>
    if seen.contains a || seen.contains b then [a,b] else []).eraseDups
  let reached := Nat.iterate reach core.length [root]
  guard (core.all fun (a,b) => reached.contains a && reached.contains b)
  RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root)

private def compareProjectedRays? (m : RawMolecule) (path : List Nat) (a b : Nat)
    (view : CanonicalSourceTree) : Option Ordering := do
  guard (a != b)
  let sides ← incidentAt? path none view
  let ray := fun id => do
    let [t] := sides.filter (fun t => (source t).atom == id && !(source t).forcedLeaf) | none
    RingCoreCopies.rayKey? m t
  let left ← ray a
  let right ← ray b
  return RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel left.rule1a right.rule1a

private def compareInCoreTree? (m : RawMolecule) (tree : CanonicalSourceTree) (path : List Nat)
    (a b : Nat) (core single : RingCoreCopies.Edges) : Option Ordering :=
  compareProjectedRays? m path a b (RingCoreCopies.project (RingCoreCopies.joins core) (RingCoreCopies.joins single) tree)

/-- Compare two physical incidences at a real occurrence after choosing which
internal multiple bonds to count once. The path starts immediately after the
root. An exterior return retains its original construction provenance. -/
def coreRayComparison? (m : RawMolecule) (root : Nat) (path : List Nat) (a b : Nat)
    (core single : RingCoreCopies.Edges) : Option Ordering := do
  compareInCoreTree? m (← coreTree? m root core) path a b core single

/-- Certify a Rule 1a comparison under all subsets of the indicated core
bonds, including any mixture of retained and suppressed pairs of pi copies. -/
def invariantCoreRay? (m : RawMolecule) (root : Nat) (path : List Nat) (a b : Nat)
    (core : RingCoreCopies.Edges) : Option Ordering := do
  let tree ← coreTree? m root core
  RingCoreCopies.projectionConsensus? core tree (compareProjectedRays? m path a b)

theorem invariantCoreRay_iff (m : RawMolecule) (root : Nat) (path : List Nat) (a b : Nat)
    (core : RingCoreCopies.Edges) (o : Ordering) :
    invariantCoreRay? m root path a b core = some o ↔
      ∀ chosen, chosen.Sublist core → coreRayComparison? m root path a b core chosen = some o := by
    cases h : coreTree? m root core with
    | none =>
      simp only [invariantCoreRay?,coreRayComparison?,h]
      constructor
      · intro eq; contradiction
      · intro bad
        have eq := bad [] (List.nil_sublist _)
        contradiction
    | some tree => simpa [invariantCoreRay?,coreRayComparison?,h] using
        RingCoreCopies.projectionConsensus_iff core tree (compareProjectedRays? m path a b) o

/-- Source-shaped cyclophane plane. The graph and coordinates supply the two
in-plane ligand priorities and signed tetrahedron. The observation supplies
the plane, pilot, bridge and physical restriction of torsion. Only bonds
joining atoms of the specified plane are internal. -/
def invariantPlaneFromRaw? (m : RawMolecule) (g : SpatialConfiguration)
    (plane : IndexedPlanarDerivedTetrahedronObservation) : Option StereoOutcome := do
  guard (g.positions.length == m.atomCount && (normalizeRawMolecule m).planarDerivedMolecularFrameOK? plane)
  let core := m.bonds.filterMap fun edge =>
    if plane.planeAtoms.contains edge.source && plane.planeAtoms.contains edge.target then
      some (edge.source,edge.target) else none
  let order ← invariantCoreRay? m plane.pilotAtom [] plane.firstReference plane.secondReference core
  let (hi,lo) ← strictReferencePairOfDecision? (some order) plane.firstReference plane.secondReference
  let a ← g.positions[hi]?
  let b ← g.positions[lo]?
  let y ← g.positions[plane.inPlaneBondAtom]?
  let z ← g.positions[plane.outOfPlaneAtom]?
  let points ← plane.planeAtoms.mapM fun i => g.positions[i]?
  guard (points.all fun p => CartesianPoint3.orientedVolume a b y p == 0)
  return .planar (← planarDescriptorOfDerivedTetrahedron? a b y z)

private def constitution? (m : RawMolecule) (p a b : Nat) : Option Ordering := do
  return RawMolecule.compareCanonicalBranchKeys (← RingMonoalkeneReport.key? m p a)
    (← RingMonoalkeneReport.key? m p b)

private def armWithDonors? (m : RawMolecule) (edge : EdgeReader) (a : Nat)
    (root : CanonicalSourceTree) : Option (List (List RawMolecule.CanonicalNatEntry) ×
      List RawMolecule.CanonicalSourceEntry) := do
  let k ← armWithEdge? m edge a root
  return (k.rule3,k.constitutional.sourceNodes.flatten.filter (fun e => tetraCandidate m e.2))

private def armEvidence? (m : RawMolecule) (read : Frame → Option Bool) (p a : Nat)
    (root : CanonicalSourceTree) :=
  armWithDonors? m (observer m read p (frames m).length []) a root

/-- A saturated, acyclic pendant has at most two configurations for each
potential tetrahedron. A duplicate or a multiple bond takes it outside this
bound. Count only to the completeness depth of the original occurrence tree. -/
private def pendantCount? (m : RawMolecule) : Nat → CanonicalSourceTree → Option Nat
  | 0,_ => none
  | d+1,t => do
    guard (!(source t).forcedLeaf)
    let cs ← (children t).mapM fun c => do
      guard (m.bondOrder (source t).atom (source c).atom == 1)
      pendantCount? m d c
    return (tetraCandidate m (source t)).toNat + cs.sum

/-- Two identical achiral pendants or three identical single-donor pendants
force a repetition at their parent for every configuration. Four rays cannot
contain more than four interchangeable groups, so two donor bits already
suffice to rule out this pigeonhole test. -/
private def forcedRepeat (m : RawMolecule) (t : CanonicalSourceTree) : Bool := Id.run do
  let ds := (children t).filterMap fun c => do
    let n ← pendantCount? m (m.atomCount+2) c
    guard (n < 2)
    return (n,RingAlkeneLocality.atomicLayers m (m.atomCount+2) (forwardTree c))
  return ds.any fun e => ds.count e > 2^e.1

/-- Compile the tetrahedral donor tree together with the same occurrence-relative
Rule 3 keys used to rank remote alkene references. Ranks count strictly lower
siblings, so equivalent siblings are never separated by their written order. -/
private structure DonorBranch where
  head : CanonicalRule3Key
  full : CanonicalRule3Key
  tree : RingAlkeneDonors.Tree

/-- For an atomic-number tie at an auxiliary carbon, compare complete
outgoing occurrences through Rule 3 before reading their donor profiles.
A tie reaching into the incoming component requires a separate dependency. -/
private def dependentRays? (m : RawMolecule) (root t : CanonicalSourceTree) (cs : List DonorBranch) :
    Option (List RingAlkeneDonors.Ray) := do
  let sides ← incidentAt? (source t).history.reverse.tail none root
  let atoms := (children t).map fun c => (source c).atom
  let rays := sides.map fun u =>
    let id := (source u).atom
    (id,atoms.idxOf? id,RingAlkeneLocality.atomicLayers m (2*m.atomCount+3) (forwardTree u))
  rays.mapM fun (atom,idx,k) => do
    let row ← rays.mapM fun (other,j,h) => do
      let o := RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel k h
      if atom == other || o != .eq then return o
      let x ← cs[← idx]?
      let y ← cs[← j]?
      return RawMolecule.compareCanonicalRule3Keys x.full y.full
    return ⟨atom,row.count .gt,idx⟩

private def donorBranch? (m : RawMolecule) (root : CanonicalSourceTree) (edge : EdgeReader) :
    Nat → CanonicalSourceTree → CanonicalSourceTree → Option CanonicalRule3Observation →
      Option DonorBranch
  | 0,_,_,_ => none
  | n+1,back,t,obs => do
    let cs ← (children t).mapM fun child => do
      let near := cut t child (some back)
      donorBranch? m root edge n near child (← edge (source back).atom near child)
    let atRoot ← m.canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation (source t) true
    let frame ← if !tetraCandidate m (source t) then some RingAlkeneDonors.Site.absent else
      match tetraOrderIn? m root (source t) with
      | some order => some (.fixed order)
      | none => if forcedRepeat m t then some .absent else (dependentRays? m root t cs).map .dependent
    let rank := fun (key : DonorBranch → CanonicalRule3Key) (c : DonorBranch) =>
      cs.countP (fun other => RawMolecule.compareCanonicalRule3Keys (key other) (key c) == .lt)
    let kids := cs.map fun c => (rank DonorBranch.head c,rank DonorBranch.full c,c.tree)
    return ⟨RawMolecule.assembleCanonicalRule3Key atRoot obs [],
      RawMolecule.assembleCanonicalRule3Key atRoot obs (RawMolecule.sortCanonicalRule3Keys (cs.map DonorBranch.full)),
      .node frame (.ofList kids)⟩

private def donorArm? (m : RawMolecule) (root projected : CanonicalSourceTree) (edge : EdgeReader)
    (a : Nat) := do
  let [t] := (children root).filter (fun t => (source t).atom == a && !(source t).forcedLeaf) | none
  let branch ← donorBranch? m projected edge (m.atomCount+2) (cut root t none) t none
  return branch.tree

private inductive EndPlan where
  | ranked (high low : Nat)
  | shared (a b donor sphere : Nat) (first second : List Nat)
  | ordered (a b : Nat) (first second : List (List Nat))
  | multiple (a b depth : Nat) (first second : RingAlkeneDonors.Tree)
  deriving DecidableEq, Repr

/-- Each end computes its constitutional comparison once. On a tie it shares
one complete occurrence tree between the two arms and both donor orders.
A single corresponding donor, a strictly ordered sequence and a branching
population require progressively more of the occurrence hierarchy. -/
private def planWithCore? (m : RawMolecule) (edge : EdgeReader)
    (project : CanonicalSourceTree → CanonicalSourceTree) (p q : Nat) : Option EndPlan := do
  let (a,b) ← exterior? m p q
  let o ← constitution? m p a b
  if let some (hi,lo) := orderSides a b o then return .ranked hi lo
  let root ← comparisonRoot? m p
  let projected := project root
  let (xs,xsDonors) ← armWithDonors? m edge a root
  let (ys,ysDonors) ← armWithDonors? m edge b root
  if xs != ys then
    let (_,o) ← firstPaired? xs ys
    let (hi,lo) ← orderSides a b o
    return .ranked hi lo
  if let ([(ax,nx)],[(ay,ny)]) := (xsDonors,ysDonors) then
    if ax == ay && nx.atom == ny.atom && nx.depth == ny.depth then
      if let (some x,some y) := (tetraOrderIn? m projected nx,tetraOrderIn? m projected ny) then
        return .shared a b nx.atom nx.depth x y
  guard (!xsDonors.isEmpty || !ysDonors.isEmpty)
  if !xsDonors.isEmpty && xsDonors.map Prod.fst == ysDonors.map Prod.fst &&
      (xsDonors.map (fun e => e.1.length)).Pairwise (· < ·) then
    let orders := fun (ds : List RawMolecule.CanonicalSourceEntry) =>
      ds.mapM fun e => tetraOrderIn? m projected e.2
    if let (some x,some y) := (orders xsDonors,orders ysDonors) then return .ordered a b x y
  return .multiple a b (m.atomCount+2) (← donorArm? m root projected edge a) (← donorArm? m root projected edge b)

private def planEnd? (m : RawMolecule) (read : Frame → Option Bool) (p q : Nat) : Option EndPlan :=
  planWithCore? m (observer m read p (frames m).length []) (donorRoot m) p q

private theorem planEnd_independent (m : RawMolecule) (p q : Nat) (f g : Frame → Option Bool)
    (h : AgreeAway p f g) : planEnd? m f p q = planEnd? m g p q := by
  have same := observer_independent m f g p (frames m).length [] (fun v hn ht _ => h v hn ht)
  simp only [planEnd?,same]

private def EndPlan.selection : EndPlan → Nat × Nat × RingAlkeneDonors.End
  | .ranked a b => (a,b,.ranked)
  | .shared a b _ _ u v => (a,b,.hands u v)
  | .ordered a b x y => (a,b,.ordered x y)
  | .multiple a b d x y => (a,b,.donors d x y)

/-- Apply the terminal-reference geometry to two ranked end plans. Reflection
of each donor frame determines the case of the descriptor. -/
def descriptorOfCumuleneEnds? (geom : Geometry) (planar : Bool) (p q : Nat)
    (near far : Nat × Nat × RingAlkeneDonors.End) : Option BlueBookP91.Descriptor := do
  let (a,b,l) := near
  let (x,y,r) := far
  let mirror := LocalizedGenericMarkedRecalculation.mirror geom
  let left ← l.first? geom
  let right ← r.first? geom
  let pseudo := (left != (← l.first? mirror)) != (right != (← r.first? mirror))
  if planar then
    let sameSide ← RingMonoalkeneReport.Exocyclic.cisArm? geom p q a b x y
    let z := (left == right) == sameSide
    return if pseudo then (if z then .seqCis else .seqTrans) else (if z then .capitalZ else .capitalE)
  let (start,other) := if left then (a,b) else (b,a)
  let (finish,last) := if right then (x,y) else (y,x)
  let hand ← RingCoreCopies.axial? geom p q start other finish last
  return if pseudo then (if hand == .Ra then .lowercaseM else .lowercaseP)
    else (if hand == .Ra then .capitalM else .capitalP)

/-- For a hydrocarbon with one maximal cumulene and no other multiple
bonds, only tetrahedral donors can break a constitutional terminal tie. No
internal edge is itself an independent source of alkene geometry. -/
private def donorAxisFromTree? (m : RawMolecule) (g : SpatialConfiguration) (chain : List Nat)
    (project : CanonicalSourceTree → CanonicalSourceTree) : Option BlueBookP91.Descriptor := do
  let (p,pi,q,qi) ← cumulatedChainTerminalFrame? chain
  let rank := planWithCore? m (fun _ _ _ => some none) project
  let near := (← rank p pi).selection
  let far := (← rank q qi).selection
  descriptorOfCumuleneEnds? (fun n => g.positions[n]?) (chain.length % 2 == 0) p q near far

private def donorAxisReading? (m : RawMolecule) (g : SpatialConfiguration) (chain : List Nat)
    (scaffold chosen : RingCoreCopies.Edges) : Option BlueBookP91.Descriptor :=
  donorAxisFromTree? m g chain (RingCoreCopies.project (RingCoreCopies.joins scaffold) (RingCoreCopies.joins chosen))

private inductive CumulenePlan where
  | fixed (reading : BlueBookP91.Descriptor)
  | copies (axis : RingCoreCopies.Edges) (read : RingCoreCopies.Edges → Option BlueBookP91.Descriptor)

/-- All copy policies use the same structural admission, coordinates and donor calculation. -/
private def cumulenePlan? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    Option CumulenePlan := do
  match RingCoreCopies.cumuleneFromRaw? m g i j with
  | some (.axial .Ra) => return .fixed .capitalM
  | some (.axial .Sa) => return .fixed .capitalP
  | some (.alkene .E) => return .fixed .capitalE
  | some (.alkene .Z) => return .fixed .capitalZ
  | _ =>
    guard (g.positions.length == m.atomCount && m.atoms.all (fun a => a.element == .C || a.element == .H))
    let chain ← RingCoreCopies.auxiliaryChain? m i j
    let core := chain.zip chain.tail
    guard (m.bonds.all fun b => b.kind == .single || RingCoreCopies.joins core b.source b.target)
    return .copies core (donorAxisReading? m g chain core)

/-- Require agreement under every choice, including the two terminal bonds. -/
def invariantCumuleneFromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) := do
  match ← cumulenePlan? m g i j with
  | .fixed d => return d
  | .copies axis read => RingCoreCopies.consensus? axis read

/-- Variables in this calculation are ordered interior edges only. The two terminal
bonds count once. A constitutional assignment is already fixed, with no variables. -/
private def interiorProblem? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    Option (RingCoreCopies.Edges × (RingCoreCopies.Edges → Option BlueBookP91.Descriptor)) := do
  match ← cumulenePlan? m g i j with
  | .fixed d => return ([],fun _ => some d)
  | .copies axis read =>
    let first :: rest := axis | none
    let last :: backward := rest.reverse | none
    return (backward.reverse,fun chosen => read (first :: (chosen ++ [last])))

/-- Diagnostic agreement across all interior choices with both terminals counted once. -/
def interiorInvariantCumuleneFromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) := do
  let (edges,read) ← interiorProblem? m g i j
  RingCoreCopies.consensus? edges read

/-- Under the terminal-bond convention, retain ordinary duplicate nodes at every
interior double bond of the maximal cumulene in the auxiliary occurrence tree. -/
def cumuleneDescriptorFromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) := do
  let (_,read) ← interiorProblem? m g i j
  read []

/-- The strict constitutional fast path compresses its search to zero variables.
The actual axis still determines which counterfactual requests are well formed. -/
private def fixedInterior? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    Option RingCoreCopies.Edges := do
  let .fixed _ ← cumulenePlan? m g i j | none
  let chain ← RingCoreCopies.chain? m i j
  return (chain.zip chain.tail).tail.dropLast

private def permits (edges chosen : RingCoreCopies.Edges)
    (fixed : Unit → Option RingCoreCopies.Edges) : Bool :=
  chosen.isSublist edges || (fixed ()).any (chosen.isSublist ·)

private theorem permits_sublist (edges face s : RingCoreCopies.Edges)
    (fixed : Unit → Option RingCoreCopies.Edges) (sub : s.Sublist face)
    (ok : permits edges face fixed = true) : permits edges s fixed = true := by
  simp only [permits, Bool.or_eq_true] at *
  rcases ok with h | h
  · exact Or.inl (List.isSublist_iff_sublist.mpr (sub.trans (List.isSublist_iff_sublist.mp h)))
  · right
    cases hf : fixed () with
    | none => simp [hf] at h
    | some es =>
      simp [hf] at h ⊢
      exact sub.trans h

/-- Replay a proposed set of interior bonds counted once. Supply the oriented
edges in their order on the perceived axis. An invalid selection is rejected. -/
def cumuleneInteriorChoice? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat)
    (chosen : RingCoreCopies.Edges) : Option BlueBookP91.Descriptor := do
  let (edges,read) ← interiorProblem? m g i j
  guard (permits edges chosen fun _ => fixedInterior? m g i j)
  read chosen

/-- Coefficient for a specified reading on a physically valid face of the policy
cube. A target of `none` asks about refusal. An outer `none` rejects the request. -/
def cumuleneInteriorInteraction? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat)
    (face : RingCoreCopies.Edges) (target : Option BlueBookP91.Descriptor) : Option Bool := do
  let (edges,read) ← interiorProblem? m g i j
  guard (permits edges face fun _ => fixedInterior? m g i j)
  -- A nonempty face admitted only by the fixed-axis fallback has constant reading.
  if face.isSublist edges then
    return RingCorePolicyChange.interaction (fun s => decide (read s = target)) face
  return false

private theorem interaction_on_problem (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat)
    (face edges : RingCoreCopies.Edges) (target : Option BlueBookP91.Descriptor)
    (read : RingCoreCopies.Edges → Option BlueBookP91.Descriptor)
    (hp : interiorProblem? m g i j = some (edges,read))
    (ok : permits edges face (fun _ => fixedInterior? m g i j) = true) :
    cumuleneInteriorInteraction? m g i j face target =
      some (RingCorePolicyChange.interaction (fun s => decide (read s = target)) face) := by
  by_cases sub : face.isSublist edges = true
  · simp [cumuleneInteriorInteraction?, hp, ok, List.isSublist_iff_sublist.mp sub]
  · have extra : (fixedInterior? m g i j).any (face.isSublist ·) = true := by
      simpa [permits, sub] using ok
    cases plan : cumulenePlan? m g i j with
    | none => simp [fixedInterior?, plan] at extra
    | some c =>
      cases c with
      | copies axis r => simp [fixedInterior?, plan] at extra
      | fixed d =>
        obtain ⟨rfl,rfl⟩ : [] = edges ∧ (fun _ => some d) = read := by
          simpa [interiorProblem?, plan] using hp
        cases face with
        | nil => simp at sub
        | cons e es =>
          simp [cumuleneInteriorInteraction?, hp, ok, RingCorePolicyChange.interaction]

/-- Every reported coefficient is the parity of actual public readings on that face. -/
theorem cumuleneInteriorInteraction_sound (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat)
    (face : RingCoreCopies.Edges) (target : Option BlueBookP91.Descriptor) (b : Bool)
    (h : cumuleneInteriorInteraction? m g i j face target = some b) :
    RingCorePolicyChange.interaction (fun s => decide (cumuleneInteriorChoice? m g i j s = target)) face = b := by
  cases hp : interiorProblem? m g i j with
  | none => simp [cumuleneInteriorInteraction?, hp] at h
  | some pair =>
    obtain ⟨edges, read⟩ := pair
    by_cases ok : permits edges face (fun _ => fixedInterior? m g i j) = true
    · rw [interaction_on_problem _ _ _ _ _ _ _ _ hp ok, Option.some.injEq] at h
      rw [← h]
      apply RingCorePolicyChange.interaction_congr
      intro s sub
      simp [cumuleneInteriorChoice?, hp, permits_sublist _ _ _ _ sub ok]
    · simp [cumuleneInteriorInteraction?, hp, ok] at h

/-- On any admitted face, XOR of the reported coefficients of its subchoices
reconstructs whether the actual public reading equals the requested letter or refusal. -/
theorem cumuleneInteriorInteraction_reconstruct (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat)
    (face : RingCoreCopies.Edges) (target : Option BlueBookP91.Descriptor)
    (accepted : (cumuleneInteriorInteraction? m g i j face target).isSome) :
    RingCorePolicyChange.interaction (fun s => (cumuleneInteriorInteraction? m g i j s target).getD false) face =
      decide (cumuleneInteriorChoice? m g i j face = target) := by
  cases hp : interiorProblem? m g i j with
  | none => simp [cumuleneInteriorInteraction?, hp] at accepted
  | some pair =>
    obtain ⟨edges,read⟩ := pair
    by_cases ok : permits edges face (fun _ => fixedInterior? m g i j) = true
    · simp [cumuleneInteriorChoice?, hp, ok]
      rw [← RingCorePolicyChange.interaction_involution (fun s => decide (read s = target)) face]
      apply RingCorePolicyChange.interaction_congr
      intro s sub
      rw [interaction_on_problem _ _ _ _ _ _ _ _ hp (permits_sublist _ _ _ _ sub ok)]
      rfl
    · simp [cumuleneInteriorInteraction?, hp, ok] at accepted

/-- Diagnose a successful public cumulene descriptor. On disagreement, return
one interior bond and the background on which that one bond changes the reading. -/
def cumuleneInteriorAudit? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) := do
  let (edges,read) ← interiorProblem? m g i j
  RingCorePolicyChange.audit? edges read

/-- A reported change uses admissible subsets of the actual interior and
replays the public descriptor before inserting exactly one further bond. -/
def IsInteriorChange (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat)
    (x : BlueBookP91.Descriptor) (c : RingCorePolicyChange.Change BlueBookP91.Descriptor) : Prop :=
  (∃ problem, interiorProblem? m g i j = some problem ∧ (c.background ++ [c.bond]).Sublist problem.1) ∧
  cumuleneInteriorChoice? m g i j c.background = some x ∧
  cumuleneInteriorChoice? m g i j (c.background ++ [c.bond]) = c.afterReading ∧
  c.afterReading ≠ some x

theorem cumuleneInteriorAudit_spec (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    match cumuleneInteriorAudit? m g i j with
    | none => cumuleneDescriptorFromRaw? m g i j = none
    | some (.invariant x) => cumuleneDescriptorFromRaw? m g i j = some x ∧
        interiorInvariantCumuleneFromRaw? m g i j = some x
    | some (.sensitive x c) => cumuleneDescriptorFromRaw? m g i j = some x ∧
        interiorInvariantCumuleneFromRaw? m g i j = none ∧ IsInteriorChange m g i j x c := by
  cases h : interiorProblem? m g i j with
  | none => simp [cumuleneInteriorAudit?,cumuleneDescriptorFromRaw?,h]
  | some problem =>
    obtain ⟨edges,read⟩ := problem
    simp [cumuleneInteriorAudit?,cumuleneDescriptorFromRaw?,interiorInvariantCumuleneFromRaw?,h]
    have spec := RingCorePolicyChange.audit_spec edges read
    cases result : RingCorePolicyChange.audit? edges read with
    | none => simpa [result,RingCorePolicyChange.Correct] using spec
    | some report =>
      cases report with
      | invariant x =>
        rw [result] at spec
        exact ⟨spec.2,spec.1⟩
      | sensitive x c =>
        rw [result] at spec
        obtain ⟨base,⟨sub,before,after,changed⟩,failed⟩ := spec
        have short := (List.sublist_append_left c.background [c.bond]).trans sub
        refine ⟨base,failed,⟨⟨_,h,sub⟩,?_,?_,changed⟩⟩
        · simpa [cumuleneInteriorChoice?,permits,h,short] using before
        · simpa [cumuleneInteriorChoice?,permits,h,sub] using after

/-- Exact public failure criterion at every assigned molecular request. -/
theorem cumuleneInteriorSensitive_iff (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat)
    (x : BlueBookP91.Descriptor) :
    (cumuleneDescriptorFromRaw? m g i j = some x ∧ interiorInvariantCumuleneFromRaw? m g i j = none) ↔
      ∃ c, cumuleneInteriorAudit? m g i j = some (.sensitive x c) ∧ IsInteriorChange m g i j x c := by
  have spec := cumuleneInteriorAudit_spec m g i j
  cases h : cumuleneInteriorAudit? m g i j with
  | none => simp [h] at spec; simp [spec]
  | some r =>
    cases r with
    | invariant y => simp [h] at spec; simp [spec.2]
    | sensitive y c =>
      simp [h] at spec
      simp [spec.1,spec.2.1]
      rintro rfl
      exact spec.2.2

/-- Apply Rule 5 to the two hands, then read the geometry of the senior
ray relative to the independently ranked reference on the opposite end. -/
def SharedHandFrame.outcome? (f : SharedHandFrame) (g : Geometry) : Option StereoOutcome := do
  let x ← LocalizedGenericMarkedRecalculation.readback? g f.firstOrder
  let y ← LocalizedGenericMarkedRecalculation.readback? g f.secondOrder
  guard (x != y)
  let sameSide ← f.rays.measure g
  return .enantiomorphicDoubleBond (if (x == .R) == sameSide then .seqCis else .seqTrans)

/-- Reflection reverses both tetrahedral hands while preserving the measured
alkene pairing. Both failures and successful sequence descriptors transport. -/
theorem SharedHandFrame.outcome_mirror (f : SharedHandFrame) (g : Geometry) :
    f.outcome? (LocalizedGenericMarkedRecalculation.mirror g) =
      (f.outcome? g).map RingMonoalkeneReport.Exocyclic.reflectBondOutcome := by
  simp only [SharedHandFrame.outcome?,LocalizedGenericMarkedRecalculation.readback_mirror,
    Frame.measure,RingMonoalkeneReport.Exocyclic.cis_mirror]
  cases LocalizedGenericMarkedRecalculation.readback? g f.firstOrder with
  | none => rfl
  | some x =>
    cases LocalizedGenericMarkedRecalculation.readback? g f.secondOrder with
    | none => cases x <;> rfl
    | some y =>
      cases cisArm? g f.rays.p f.rays.q f.rays.a f.rays.b f.rays.x f.rays.y with
      | none => cases x <;> cases y <;> rfl
      | some c => cases x <;> cases y <;> cases c <;> rfl

/-- Keep each ranked end or its occurrence-relative tetrahedral comparisons
until coordinates determine both senior rays. -/
inductive BondPlan where
  | ordinary (label : AlkeneEZ)
  | shared (frame : SharedHandFrame)
  | coupled (rays : Frame) (left right : RingAlkeneDonors.End)
  deriving DecidableEq, Repr

def BondPlan.outcome? (g : Geometry) : BondPlan → Option StereoOutcome
  | .ordinary .E => some (.alkene .E)
  | .ordinary .Z => some (.alkene .Z)
  | .shared f => f.outcome? g
  | .coupled f l r =>
    let gm := LocalizedGenericMarkedRecalculation.mirror g
    RingAlkeneDonors.combine? (l.first? g) (r.first? g) (l.first? gm) (r.first? gm) (f.measure g)

private def assembleEnds? (read : Frame → Option Bool) (p q : Nat) (l r : EndPlan) : Option BondPlan := do
  match l,r with
  | .ranked a b, .ranked x y =>
    return .ordinary (if ← read ⟨p,q,a,b,x,y⟩ then .Z else .E)
  | .shared a b donor d u v, .ranked x y => return .shared ⟨⟨p,q,a,b,x,y⟩,donor,d,u,v⟩
  | .ranked x y, .shared a b donor d u v => return .shared ⟨⟨q,p,a,b,x,y⟩,donor,d,u,v⟩
  | l,r =>
    let (a,b,left) := l.selection
    let (x,y,right) := r.selection
    return .coupled ⟨p,q,a,b,x,y⟩ left right

def bondPlan? (m : RawMolecule) (readings : Readings) (i j : Nat) : Option BondPlan := do
  let p := min i j
  let q := max i j
  guard (RingAlkeneConfiguration.supported m && m.atoms.all (fun a => a.element == .C || a.element == .H) &&
    m.bondOrder p q == 2 && readings.map Prod.fst == frames m)
  let read := lookup (readings.flatMap fun (f,v) => f.expand v)
  assembleEnds? read p q (← planEnd? m read p q) (← planEnd? m read q p)

/-- Coordinate reader for ordinary and enantiomorphic double bonds, including
interacting tetrahedral donors at either or both endpoints. -/
def stereoFromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option StereoOutcome := do
  guard (g.positions.length == m.atomCount)
  let geom := fun v => g.positions[v]?
  let plan ← bondPlan? m ((frames m).map fun f => (f,f.measure geom)) i j
  plan.outcome? geom

open LocalizedGenericMarkedRecalculation (mirror) in
/-- Reflecting every coordinate preserves ordinary E/Z and refusal, and
interchanges seqCis and seqTrans for every molecular graph and bond. -/
theorem stereoFromRaw_mirror (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    stereoFromRaw? m ⟨g.positions.map CartesianPoint3.reflectX⟩ i j =
      (stereoFromRaw? m g i j).map RingMonoalkeneReport.Exocyclic.reflectBondOutcome := by
  let geom : Geometry := fun n => g.positions[n]?
  have coord : (fun n => (g.positions.map CartesianPoint3.reflectX)[n]?) = mirror geom := by
    funext n
    simp [geom,mirror]
  simp only [stereoFromRaw?,List.length_map,coord,Frame.measure,RingMonoalkeneReport.Exocyclic.cis_mirror]
  change (do guard (g.positions.length == m.atomCount)
             let plan ← bondPlan? m ((frames m).map fun f => (f,f.measure geom)) i j
             plan.outcome? (mirror geom)) = _
  cases (g.positions.length == m.atomCount) with
  | false => rfl
  | true =>
    change (bondPlan? m ((frames m).map fun f => (f,f.measure geom)) i j).bind
      (fun plan => plan.outcome? (mirror geom)) = ((bondPlan? m ((frames m).map fun f => (f,f.measure geom)) i j).bind
        (fun plan => plan.outcome? geom)).map _
    cases bondPlan? m ((frames m).map fun f => (f,f.measure geom)) i j with
    | none => rfl
    | some plan =>
      cases plan with
      | ordinary label => cases label <;> rfl
      | shared fr => exact fr.outcome_mirror geom
      | coupled f l r =>
        change RingAlkeneDonors.combine? _ _ (l.first? (mirror (mirror geom)))
          (r.first? (mirror (mirror geom))) (f.measure (mirror geom)) = _
        rw [LocalizedChemicalRingOrientationInduction.mirror_mirror]
        simp only [Frame.measure,RingMonoalkeneReport.Exocyclic.cis_mirror]
        exact RingAlkeneDonors.combine_reflection ..

theorem fromRaw_swap (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    fromRaw? m g i j = fromRaw? m g j i := by
  unfold fromRaw? fromReadings?
  rw [Nat.min_comm i j,Nat.max_comm i j]

/-- Two bridge paths connect the two ends that require auxiliary ranking.
Each comparison selects the path cis to the independent reference at the
other bond. The two final E/Z labels agree in all four geometric cases. -/
theorem paired_path_parity (cisFirstA cisFirstB : Bool) :
    RingEndocyclicClosure.descriptor cisFirstA cisFirstB true =
      RingEndocyclicClosure.descriptor cisFirstB cisFirstA true := by
  cases cisFirstA <;> cases cisFirstB <;> rfl

end TetraStereo.Engine.RingAlkeneAuxiliary
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.fromRaw_swap
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.paired_path_parity
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.exterior_readEdges
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.Frame.expand_measure
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.pairedDifference_sound
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.changing_target
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.SharedHandFrame.outcome_mirror
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.stereoFromRaw_mirror

assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.cumuleneInteriorAudit_spec
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.cumuleneInteriorSensitive_iff
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.cumuleneInteriorInteraction_reconstruct
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.cumuleneInteriorInteraction_sound
