import TetraStereo.Engine.RingAlkenePendantExchange
import TetraStereo.Engine.RingCorePolicyChange
import TetraStereo.Engine.RingCoreCopies
import TetraStereo.OneCenter.CIPObservedPlanarSpatialConformance
import TetraStereo.OneCenter.P91DescriptorSyntax
import TetraStereo.Engine.RingAlkeneDonors

/-! Occurrence-relative Rule 3 for isolated C=C bonds on fully written graphs
with carbon, hydrogen, saturated oxygen and monovalent halogens. Both references for a remote bond are ranked on the actual occurrence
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

/-- Identical terminal ligands at one end certify a nonstereogenic remote
double bond. The exchange preserves every atom and bond and fixes incident
ligands at all other atoms, by `RingTerminalPair.Equivalent.swap_symmetry`
and `other_ligands_fixed`. Missing coordinates never create this witness. -/
def terminalPair (m : RawMolecule) (p q : Nat) : Bool := Id.run do
  let some (a,b) := exterior? m p q | return false
  if m.writtenNeighbors a != [p] || m.writtenNeighbors b != [p] then return false
  if h : p < m.atomCount ∧ a < m.atomCount ∧ b < m.atomCount then
    return decide (RingTerminalPair.Equivalent m ⟨p,h.1⟩ ⟨a,h.2.1⟩ ⟨b,h.2.2⟩)
  return false

private theorem terminalPair_sound {m : RawMolecule} {p q : Nat} (ok : terminalPair m p q = true) :
    ∃ i a b : RingTerminalPair.Atom m, i.val = p ∧ exterior? m p q = some (a.val,b.val) ∧
      RingTerminalPair.Equivalent m i a b := by
  cases ex : exterior? m p q with
  | none => simp [terminalPair,ex] at ok
  | some pair =>
    obtain ⟨a,b⟩ := pair
    by_cases leaves : m.writtenNeighbors a = [p] ∧ m.writtenNeighbors b = [p]
    · by_cases h : p < m.atomCount ∧ a < m.atomCount ∧ b < m.atomCount
      · exact ⟨⟨p,h.1⟩,⟨a,h.2.1⟩,⟨b,h.2.2⟩,rfl,rfl,by simpa [terminalPair,ex,leaves.1,leaves.2,h] using ok⟩
      · simp [terminalPair,ex,leaves.1,leaves.2,h] at ok
    · have failed : m.writtenNeighbors a ≠ [p] ∨ m.writtenNeighbors b ≠ [p] := by tauto
      simp [terminalPair,ex,failed] at ok

/-- The two actual exterior ligands can be exchanged while preserving every
atom record and bond. Every ligand at any other focus remains fixed. -/
theorem terminalPair_exchange {m : RawMolecule} {p q : Nat} (ok : terminalPair m p q = true) :
    ∃ i a b : RingTerminalPair.Atom m, i.val = p ∧ (m.writtenNeighbors p).erase q = [a.val,b.val] ∧
      a ≠ b ∧ (∀ v, m.atoms.get (Equiv.swap a b v) = m.atoms.get v) ∧
      Equiv.swap a b ∈ m.toMoleculeGraph.Aut ∧
      ∀ k v, k ≠ i → m.toMoleculeGraph.Adj k v → Equiv.swap a b v = v := by
  obtain ⟨i,a,b,root,read,pair⟩ := terminalPair_sound ok
  refine ⟨i,a,b,root,?_,pair.1,pair.swap_symmetry.1,pair.swap_symmetry.2,
    fun _ _ other adj => pair.other_ligands_fixed other adj⟩
  unfold exterior? at read
  split at read <;> simp_all

/-- A terminal pair at either end, or a verified exchange of saturated
pendants at either end, rules out a geometric descriptor for this bond. -/
def nonstereogenicBond (m : RawMolecule) (p q : Nat) : Bool :=
  terminalPair m p q || terminalPair m q p ||
    (RingAlkenePendantExchange.check? m p q).isSome || (RingAlkenePendantExchange.check? m q p).isSome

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
    if nonstereogenicBond m n.atom f.atom then
      return some ⟨bond,n.atom,f.atom,some entry,.nonstereogenic⟩
    guard (!active.contains bond)
    match fuel with
    | 0 => none
    | d+1 =>
      let next := observer m read center d (bond::active)
      let (a,b) ← reference? m next near far
      let (x,y) ← reference? m next far near
      let cis ← read ⟨n.atom,f.atom,a,b,x,y⟩
      return some ⟨bond,n.atom,f.atom,some entry,if cis then .seqcis else .seqtrans⟩

/-- Every certified nonstereogenic bond supplies an actual Rule 3 observation at
a remote real double bond for every geometry, dependency stack and fuel. -/
private theorem observer_of_nonstereogenicBond (m : RawMolecule) (read : Frame → Option Bool)
    (center fuel entry : Nat) (active : List (Nat × Nat)) (near far : CanonicalSourceTree)
    (realNear : (source near).forcedLeaf = false) (realFar : (source far).forcedLeaf = false)
    (dbl : m.bondOrder (source near).atom (source far).atom = 2)
    (hn : (source near).atom ≠ center) (hf : (source far).atom ≠ center)
    (twins : nonstereogenicBond m (source near).atom (source far).atom) :
    observer m read center fuel active entry near far =
      some (some ⟨(min (source near).atom (source far).atom,max (source near).atom (source far).atom),
        (source near).atom,(source far).atom,some entry,.nonstereogenic⟩) := by
  cases fuel <;> simp only [observer,realNear,realFar,dbl,Bool.false_or,twins,ite_true] <;> simp [hn,hf,guard]

/-- Geometry belonging to an active dependency, or incident on the original
focus, cannot affect any newly resolved observation anywhere in the recursion.
This applies to both incoming and outgoing components after reorientation. -/
private theorem observer_congr (m : RawMolecule) (f g : Frame → Option Bool)
    (p fuel : Nat) (active : List (Nat × Nat))
    (h : ∀ v : Frame, v.p ≠ p → v.q ≠ p → (min v.p v.q,max v.p v.q) ∉ active →
      nonstereogenicBond m v.p v.q = false → f v = g v) :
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
    by_cases twins : nonstereogenicBond m n.atom t.atom
    · dsimp only [n,t] at twins
      simp only [observer,twins,ite_true]
    have same (a b x y : Nat) : f ⟨n.atom,t.atom,a,b,x,y⟩ = g ⟨n.atom,t.atom,a,b,x,y⟩ :=
      h _ hn ht cycle (Bool.eq_false_iff.mpr twins)
    dsimp only [bond,n,t] at step same
    simp only [observer,step,same]

private theorem observer_independent (m : RawMolecule) (f g : Frame → Option Bool)
    (p fuel : Nat) (active : List (Nat × Nat))
    (h : ∀ v : Frame, v.p ≠ p → v.q ≠ p → (min v.p v.q,max v.p v.q) ∉ active → f v = g v) :
    observer m f p fuel active = observer m g p fuel active :=
  observer_congr m f g p fuel active (fun v hn ht free _ => h v hn ht free)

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

/-- Replacing or erasing all physical readings on certified nonstereogenic
bonds at once preserves the entire ligand ranking, through arbitrarily
nested reference dependencies, for every molecule and queried endpoint. -/
theorem endPriority_ignores_nonstereogenic (m : RawMolecule) (p q : Nat) (read replacement : Frame → Option Bool) :
    endPriority? m (fun f => if nonstereogenicBond m f.p f.q
      then replacement f else read f) p q = endPriority? m read p q := by
  have same := observer_congr m _ read p (frames m).length [] (fun v _ _ _ no =>
    show (if nonstereogenicBond m v.p v.q then replacement v else read v) = read v by simp [no])
  simp only [endPriority?,rootedKey?,same]

theorem changing_target (m : RawMolecule) (p q : Nat) (read replacement : Frame → Option Bool) :
    endPriority? m (fun f => if (f.p = p ∧ f.q = q) ∨ (f.p = q ∧ f.q = p)
      then replacement f else read f) p q = endPriority? m read p q := by
  apply endPriority_independent
  intro f hp hq
  simp [hp,hq]

/-- A missing observation belongs to a particular rerooted occurrence. Its
two cut components distinguish different visits to the same physical bond. -/
private abbrev Slot := Nat × CanonicalSourceTree × CanonicalSourceTree
private abbrev Guess := Slot → Option OfficialRule3Geometry

private def geometries : List (Option OfficialRule3Geometry) :=
  [none,some .nonstereogenic,some .seqtrans,some .seqcis]

private theorem geometry_mem (v : Option OfficialRule3Geometry) : v ∈ geometries := by
  cases v with
  | none => decide
  | some g => cases g <;> decide

/-- Enumerate lazily. Each completed observation table is checked before the
next is constructed. A single refusal or a change of winning ligand stops the search. -/
private def everyObservation (test : Guess → Bool) : List Slot → Guess → Bool
  | [],g => test g
  | s::ss,g => geometries.all fun v => everyObservation test ss (Function.update g s v)

private theorem everyObservation_iff (test : Guess → Bool) (slots : List Slot) (g : Guess) :
    everyObservation test slots g = true ↔
      ∀ h : Guess, (∀ s, s ∉ slots → h s = g s) → test h = true := by
  induction slots generalizing g with
  | nil =>
    constructor
    · intro result h same
      have eq : h = g := funext (fun s => same s (by simp))
      exact eq ▸ result
    · intro all; exact all g (fun _ _ => rfl)
  | cons s ss ih =>
    simp only [everyObservation,List.all_eq_true,ih]
    constructor
    · intro all h same
      apply all (h s) (geometry_mem _) h
      intro v outside
      by_cases hit : v = s
      · subst v; simp
      · simpa [Function.update_of_ne hit] using same v (by simp [hit,outside])
    · intro all val _ h same
      apply all h
      intro v outside
      have hv : v ≠ s ∧ v ∉ ss := by simpa using outside
      simpa [Function.update_of_ne hv.1] using same v hv.2

private def MayVary (m : RawMolecule) (center : Nat) (edge : EdgeReader) (s : Slot) : Prop :=
  let p := source s.2.1
  let q := source s.2.2
  p.forcedLeaf = false ∧ q.forcedLeaf = false ∧ p.atom ≠ center ∧ q.atom ≠ center ∧
    m.bondOrder p.atom q.atom = 2 ∧ edge s.1 s.2.1 s.2.2 = none

private instance {m center edge s} : Decidable (MayVary m center edge s) := by unfold MayVary; infer_instance

private def unresolved (m : RawMolecule) (center : Nat) (edge : EdgeReader) :
    Nat → CanonicalSourceTree → CanonicalSourceTree → List Slot
  | 0,_,_ => []
  | d+1,back,t => (children t).flatMap fun child =>
    let near := cut t child (some back)
    let entry := (source back).atom
    let slot := (entry,near,child)
    (if MayVary m center edge slot then [slot] else []) ++ unresolved m center edge d near child

private theorem unresolved_failed (m : RawMolecule) (p : Nat) (edge : EdgeReader)
    (fuel : Nat) (back t : CanonicalSourceTree) (s : Slot) (mem : s ∈ unresolved m p edge fuel back t) :
    MayVary m p edge s := by
  induction fuel generalizing back t with
  | zero => simp [unresolved] at mem
  | succ d ih =>
    obtain ⟨child,_,h⟩ := List.mem_flatMap.mp mem
    rcases List.mem_append.mp h with head | sub
    · split at head
      · rename_i found
        simp only [List.mem_singleton] at head
        subst s
        exact found
      · simp at head
    · exact ih _ _ sub

private def completeOccurrences (edge : EdgeReader) (slots : List Slot) (guess : Guess) : EdgeReader :=
  fun entry near far =>
    let s := (entry,near,far)
    if s ∈ slots then
      let p := (source near).atom
      let q := (source far).atom
      some ((guess s).map fun v => ⟨(min p q,max p q),p,q,some entry,v⟩)
    else edge entry near far

private def rankWithOccurrences? (m : RawMolecule) (edge : EdgeReader) (root : CanonicalSourceTree)
    (a b : Nat) (slots : List Slot) (guess : Guess) : Option Rank := do
  let filled := completeOccurrences edge slots guess
  let x ← armWithEdge? m filled a root
  let y ← armWithEdge? m filled b root
  let (depth,order) ← pairedOrder? x y
  strict? a b (some depth) order

private def certainRank? (m : RawMolecule) (edge : EdgeReader) (root : CanonicalSourceTree)
    (a b : Nat) (slots : List Slot) : Option Rank := do
  let rank := rankWithOccurrences? m edge root a b slots
  let first ← rank (fun _ => none)
  guard (everyObservation (fun g => rank g == some first) slots (fun _ => none))
  return first

/-- Every combination of missing occurrence readings gives exactly the
returned senior, junior and deciding sphere with the actual key assembler
and sibling sorting. This includes the absence of an observation. -/
private theorem certainRank_iff (m : RawMolecule) (edge : EdgeReader) (root : CanonicalSourceTree)
    (a b : Nat) (slots : List Slot) (r : Rank) :
    certainRank? m edge root a b slots = some r ↔
      ∀ g, rankWithOccurrences? m edge root a b slots g = some r := by
  let rank := rankWithOccurrences? m edge root a b slots
  have restrict (g : Guess) : rank (fun s => if s ∈ slots then g s else none) = rank g := by
    have eq : completeOccurrences edge slots (fun s => if s ∈ slots then g s else none) =
        completeOccurrences edge slots g := by
      funext entry near far
      by_cases h : (entry,near,far) ∈ slots <;> simp [completeOccurrences,h]
    simp only [rank,rankWithOccurrences?,eq]
  unfold certainRank?
  change (do let first ← rank (fun _ => none); guard (everyObservation (fun g => rank g == some first) slots (fun _ => none)); pure first) = _ ↔ _
  constructor
  · intro ok g
    obtain ⟨first,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    by_cases yes : everyObservation (fun g => rank g == some first) slots (fun _ => none)
    · simp [yes] at rest
      subst first
      have h := (everyObservation_iff _ _ _).mp yes (fun s => if s ∈ slots then g s else none)
        (fun s outside => by simp [outside])
      simpa [restrict] using h
    · simp [yes,guard] at rest
  · intro total
    have all : everyObservation (fun g => rank g == some r) slots (fun _ => none) :=
      (everyObservation_iff _ _ _).mpr (fun g _ => by simp [rank,total])
    have first : rank (fun _ => none) = some r := total _
    simp [first,all]

private structure MissingRank (m : RawMolecule) (p : Nat) (edge : EdgeReader) where
  a : Nat
  b : Nat
  root : CanonicalSourceTree
  slots : List Slot
  unknown : ∀ s ∈ slots, MayVary m p edge s

private def missingRank? (m : RawMolecule) (edge : EdgeReader) (p q : Nat) : Option (MissingRank m p edge) := do
  let (a,b) ← exterior? m p q
  let x ← RingMonoalkeneReport.key? m p a
  let y ← RingMonoalkeneReport.key? m p b
  guard (RawMolecule.compareCanonicalBranchKeys x y == .eq)
  let k ← m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation
    (m.atomCount+2) (canonicalCenterRoot p)
  guard k.complete
  let root ← k.sourceTree?
  let missing := fun arm => do
    let [t] := (children root).filter (fun t => (source t).atom == arm && !(source t).forcedLeaf) | none
    let back := cut root t none
    return (⟨unresolved m p edge (m.atomCount+2) back t,
      unresolved_failed m p edge (m.atomCount+2) back t⟩ : {ss : List Slot // ∀ s ∈ ss, MayVary m p edge s})
  let xs ← missing a
  let ys ← missing b
  let slots := xs.val ++ ys.val
  guard (!slots.isEmpty)
  return ⟨a,b,root,slots,fun s h => (List.mem_append.mp h).elim (xs.property s) (ys.property s)⟩

private def rankAfterMissing? (m : RawMolecule) (p q : Nat) (edge : EdgeReader) : Option Rank := do
  let u ← missingRank? m edge p q
  certainRank? m edge u.root u.a u.b u.slots

/-- Try the exact occurrence reader first. For a constitutional tie that it
cannot decide, retain every unresolved remote real double-bond occurrence as
a separate unknown. Earlier nested references that also failed receive their
own unknown, regardless of their distance from the original root. -/
def certainEndPriority? (m : RawMolecule) (read : Frame → Option Bool) (p q : Nat) : Option Rank := do
  if let some r := endPriority? m read p q then return r
  rankAfterMissing? m p q (observer m read p (frames m).length [])

/-- For every graph a returned rank either comes directly from the strict
reader or is unanimous over all independent readings of the unknown
occurrences found in the two constitutionally tied arms. -/
theorem certainEndPriority_iff (m : RawMolecule) (read : Frame → Option Bool) (p q : Nat) (r : Rank) :
    let edge := observer m read p (frames m).length []
    certainEndPriority? m read p q = some r ↔ endPriority? m read p q = some r ∨
      (endPriority? m read p q = none ∧ ∃ u, missingRank? m edge p q = some u ∧
        ∀ g, rankWithOccurrences? m edge u.root u.a u.b u.slots g = some r) := by
  dsimp only
  cases first : endPriority? m read p q with
  | some rank => simp [certainEndPriority?,first]
  | none => simp [certainEndPriority?,first,rankAfterMissing?,Option.bind_eq_some_iff,certainRank_iff]

theorem certainEndPriority_independent (m : RawMolecule) (p q : Nat) (f g : Frame → Option Bool)
    (h : AgreeAway p f g) : certainEndPriority? m f p q = certainEndPriority? m g p q := by
  have eq := observer_independent m f g p (frames m).length [] (fun v hn ht _ => h v hn ht)
  simp only [certainEndPriority?,endPriority_independent m p q f g h,eq]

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
  guard (RingAlkeneConfiguration.supportedWithIsotopes m &&
    m.bondOrder p q == 2 && readings.map Prod.fst == frames m)
  let bits := readings.flatMap fun (f,v) => f.expand v
  let l ← certainEndPriority? m (lookup bits) p q
  let r ← certainEndPriority? m (lookup bits) q p
  let cis ← lookup bits ⟨p,q,l.senior,l.junior,r.senior,r.junior⟩
  return ⟨l,r,if cis then .Z else .E⟩

/-- One unranked pairing per physical bond, shared by both directions and
by every occurrence of that bond in a ring digraph. -/
private def Frame.bond (f : Frame) : Nat × Nat := (min f.p f.q,max f.p f.q)

private def unknownRemote (ij : Nat × Nat) (row : Frame × Option Bool) : Bool :=
  row.2.isNone && row.1.bond != ij

/-- Fill deliberately unspecified remote pairings. The queried bond and
all supplied observations retain their original physical pairings. -/
def completeRemote (i j : Nat) (partialTable : Readings) (choice : Nat × Nat → Bool) : Readings :=
  partialTable.map fun row =>
    if unknownRemote (min i j,max i j) row then (row.1,some (choice row.1.bond)) else row

/-- Read a partial table only if *every* completion of its remote pairings
produces the same full report, including both senior ligands and their
deciding spheres. A refusal on any completion vetoes the assignment. -/
def fromPartialReadings? (m : RawMolecule) (partialTable : Readings) (i j : Nat) : Option Report :=
  let unknown := (partialTable.filter (unknownRemote (min i j,max i j))).map (fun row => row.1.bond)
  if unknown.isEmpty then fromReadings? m partialTable i j else
    RingCoreCopies.consensus? unknown (fun mask =>
      fromReadings? m (completeRemote i j partialTable mask.contains) i j)

theorem fromPartialReadings_iff (m : RawMolecule) (partialTable : Readings) (i j : Nat) (r : Report) :
    fromPartialReadings? m partialTable i j = some r ↔
      ∀ choice : Nat × Nat → Bool, fromReadings? m (completeRemote i j partialTable choice) i j = some r := by
  let unknown := (partialTable.filter (unknownRemote (min i j,max i j))).map fun row => row.1.bond
  have mem (row) (h : row ∈ partialTable) (u : unknownRemote (min i j,max i j) row) : row.1.bond ∈ unknown :=
    List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨h,u⟩,rfl⟩
  change (if unknown.isEmpty then _ else _) = some r ↔ _
  by_cases empty : unknown.isEmpty
  · rw [if_pos empty]
    have unchanged (choice) : completeRemote i j partialTable choice = partialTable := by
      unfold completeRemote
      conv_rhs => rw [← List.map_id partialTable]
      apply List.map_congr_left
      intro row hr
      have no : ¬unknownRemote (min i j,max i j) row := by
        intro yes
        have := mem row hr yes
        simp [List.isEmpty_iff.mp empty] at this
      simp [no]
    simp only [unchanged]
    exact ⟨fun h _ => h,fun h => h (fun _ => false)⟩
  · rw [if_neg empty,RingCoreCopies.consensus_iff]
    constructor
    · intro all choice
      have test := all (unknown.filter choice) (List.filter_sublist ..)
      suffices agree : completeRemote i j partialTable (unknown.filter choice).contains =
          completeRemote i j partialTable choice by rwa [agree] at test
      apply List.map_congr_left
      intro row hr
      by_cases u : unknownRemote (min i j,max i j) row
      · have present := mem row hr u
        have bit : (unknown.filter choice).contains row.1.bond = choice row.1.bond := by
          apply Bool.eq_iff_iff.mpr
          simp [present]
        simp only [u,ite_true,bit]
      · simp [u]
    · intro all mask _
      exact all mask.contains

/-- Reads one isolated alkene on a supported valence-complete neutral graph,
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

/-- A complete component incident to an occurrence of a tetrahedral donor. -/
structure DonorRay where
  atom : Nat
  key : RawMolecule.CanonicalBranchKey

private def allRealKnown (m : RawMolecule) (ray : DonorRay) : Bool :=
  ray.key.sourceOccurrences.all fun (_,n) => !n.forcedLeaf && (m.atomMassAt? n.atom).isSome

/-- The full Rule 1a comparison can decide even on the component returning
towards the alkene. A mass decision requires both complete components to
contain only real atoms of known mass and the preceding Rule 1b keys to tie. -/
def donorRayBefore (m : RawMolecule) (a b : DonorRay) : Bool :=
  let one := RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel a.key.rule1a b.key.rule1a
  one == .gt || (one == .eq && allRealKnown m a && allRealKnown m b &&
    RawMolecule.compareSparseCanonicalLayers RawMolecule.compareRule1bRootDistance a.key.rule1b b.key.rule1b == .eq &&
    RawMolecule.compareSparseCanonicalLayers compare a.key.rule2 b.key.rule2 == .gt)

theorem donorRayBefore_iff (m : RawMolecule) (a b : DonorRay) :
    donorRayBefore m a b = true ↔
      RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
        a.key.rule1a b.key.rule1a = .gt ∨
      (RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
        a.key.rule1a b.key.rule1a = .eq ∧
       (∀ e ∈ a.key.sourceOccurrences, e.2.forcedLeaf = false ∧ (m.atomMassAt? e.2.atom).isSome) ∧
       (∀ e ∈ b.key.sourceOccurrences, e.2.forcedLeaf = false ∧ (m.atomMassAt? e.2.atom).isSome) ∧
       RawMolecule.compareSparseCanonicalLayers RawMolecule.compareRule1bRootDistance
         a.key.rule1b b.key.rule1b = .eq ∧
       RawMolecule.compareSparseCanonicalLayers compare a.key.rule2 b.key.rule2 = .gt) := by
  simp [donorRayBefore,allRealKnown,List.all_eq_true,and_assoc]

theorem donorRayBefore_constitution {m : RawMolecule} {a b : DonorRay} (win : donorRayBefore m a b) :
    RawMolecule.compareCanonicalBranchKeys a.key b.key = .gt := by
  rcases (donorRayBefore_iff ..).mp win with one | ⟨one,_,_,origins,mass⟩
  · simp [RawMolecule.compareCanonicalBranchKeys,compareLex,Ordering.byKey,one]
  · simp [RawMolecule.compareCanonicalBranchKeys,compareLex,Ordering.byKey,one,origins,mass]

/-- A ring closure across a real single bond supplies its neighbour's
position in the physical tetrahedron. The occurrence remains a terminal
duplicate when its constitutional component is ranked. -/
def donorHead (m : RawMolecule) (root : Nat) (path : List Nat) (side : CanonicalSourceTree) : Bool :=
  let n := source side
  let site := path.getLast?.getD root
  let history := (root :: path).reverse
  match n.provenance with
  | .realAtom => true
  | .ringDuplicate d => (children side).isEmpty && n.parent == site && m.bondOrder site n.atom == 1 &&
      n.history == n.atom :: history && (root :: path).idxOf? n.atom == some d
  | _ => false

theorem donorHead_ring_iff {m : RawMolecule} {root : Nat} {path : List Nat} {side : CanonicalSourceTree} {d : Nat}
    (kind : (source side).provenance = .ringDuplicate d) :
    donorHead m root path side = true ↔ (children side).isEmpty = true ∧
      (source side).parent = path.getLast?.getD root ∧ m.bondOrder (path.getLast?.getD root) (source side).atom = 1 ∧
      (source side).history = (source side).atom :: (root :: path).reverse ∧
      (root :: path).idxOf? (source side).atom = some d := by
  simp [donorHead,kind,and_assoc]

def donorRays? (m : RawMolecule) (root : Nat) (path : List Nat)
    (view : CanonicalSourceTree) : Option (List DonorRay) := do
  let site := path.getLast?.getD root
  let ns := m.writtenNeighbors site
  guard (m.atomZAt site == 6 && ns.length == 4 && decide (RingSilentPair.Neighbors m site ns))
  let sides ← incidentAt? path none view
  guard (sides.all (donorHead m root path) && decide ((sides.map (fun t => (source t).atom)).Perm ns))
  sides.mapM fun side => do
    let key ← component? m remoteDistance (fun _ _ _ => some none) (2*m.atomCount+3) 1 view side none
    return ⟨(source side).atom,key.constitutional⟩

private def strictDonorOrder? (m : RawMolecule) (rays : List DonorRay) : Option (List Nat) := do
  let sorted ← rays.permutations'.find? fun order => decide (order.Pairwise (fun a b => donorRayBefore m a b = true))
  return sorted.map DonorRay.atom

/-- Rebuild the physical donor rays in a projected copy policy, including
the full cut back towards the focus, and check all six comparisons. -/
def projectedDonorOrder? (m : RawMolecule) (root : Nat) (path : List Nat)
    (view : CanonicalSourceTree) : Option (List Nat) := do
  strictDonorOrder? m (← donorRays? m root path view)

theorem projectedDonorOrder_sound {m : RawMolecule} {root : Nat} {path order : List Nat} {view}
    (read : projectedDonorOrder? m root path view = some order) :
    ∃ (rays ranked : List DonorRay), donorRays? m root path view = some rays ∧ ranked.Perm rays ∧
      ranked.Pairwise (fun a b => donorRayBefore m a b = true) ∧ ranked.map DonorRay.atom = order := by
  obtain ⟨rays,found,next⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨row,selected,ids⟩ := Option.bind_eq_some_iff.mp next
  exact ⟨rays,row,found,List.mem_permutations'.mp (List.mem_of_find?_eq_some selected),
    of_decide_eq_true (List.find?_some (p := fun (order : List DonorRay) => decide
      (order.Pairwise (fun a b => donorRayBefore m a b = true))) selected),Option.some.inj ids⟩

/-- Certify a donor order that survives every choice of the internal
multiple-bond copies in a supplied connected stereogenic core. -/
def invariantDonorOrder? (m : RawMolecule) (root : Nat) (path : List Nat) (core : RingCoreCopies.Edges) := do
  let tree ← coreTree? m root core
  RingCoreCopies.projectionConsensus? core tree (projectedDonorOrder? m root path)

theorem invariantDonorOrder_iff (m : RawMolecule) (root : Nat) (path order : List Nat)
    (core : RingCoreCopies.Edges) :
    invariantDonorOrder? m root path core = some order ↔ ∃ tree, coreTree? m root core = some tree ∧
      ∀ chosen, chosen.Sublist core → projectedDonorOrder? m root path
        (RingCoreCopies.project (RingCoreCopies.joins core) (RingCoreCopies.joins chosen) tree) = some order := by
  simp [invariantDonorOrder?,Option.bind_eq_some_iff,RingCoreCopies.projectionConsensus_iff]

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

private def standardDonorSite? (m : RawMolecule) (root : CanonicalSourceTree)
    (repeatSite : CanonicalSourceTree → Bool) (t : CanonicalSourceTree) (cs : List DonorBranch) :
    Option RingAlkeneDonors.Site :=
  if !tetraCandidate m (source t) then some .absent else
    match tetraOrderIn? m root (source t) with
    | some order => some (.fixed order)
    | none => if repeatSite t then some .absent else (dependentRays? m root t cs).map .dependent

private def donorBranch? (m : RawMolecule) (edge : EdgeReader)
    (site? : CanonicalSourceTree → List DonorBranch → Option RingAlkeneDonors.Site) :
    Nat → CanonicalSourceTree → CanonicalSourceTree → Option CanonicalRule3Observation →
      Option DonorBranch
  | 0,_,_,_ => none
  | n+1,back,t,obs => do
    let cs ← (children t).mapM fun child => do
      let near := cut t child (some back)
      donorBranch? m edge site? n near child (← edge (source back).atom near child)
    let atRoot ← m.canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation (source t) true
    let frame ← site? t cs
    let rank := fun (key : DonorBranch → CanonicalRule3Key) (c : DonorBranch) =>
      cs.countP (fun other => RawMolecule.compareCanonicalRule3Keys (key other) (key c) == .lt)
    let kids := cs.map fun c => (rank DonorBranch.head c,rank DonorBranch.full c,c.tree)
    return ⟨RawMolecule.assembleCanonicalRule3Key atRoot obs [],
      RawMolecule.assembleCanonicalRule3Key atRoot obs (RawMolecule.sortCanonicalRule3Keys (cs.map DonorBranch.full)),
      .node frame (.ofList kids)⟩

private def compileDonorArm? (m : RawMolecule) (root : CanonicalSourceTree) (edge : EdgeReader)
    (a : Nat) (site? : CanonicalSourceTree → List DonorBranch → Option RingAlkeneDonors.Site) := do
  let [t] := (children root).filter (fun t => (source t).atom == a && !(source t).forcedLeaf) | none
  let branch ← donorBranch? m edge site? (m.atomCount+2) (cut root t none) t none
  return branch.tree

private def donorArm? (m : RawMolecule) (root projected : CanonicalSourceTree) (edge : EdgeReader)
    (a : Nat) (repeatSite : CanonicalSourceTree → Bool := forcedRepeat m) :=
  compileDonorArm? m root edge a (standardDonorSite? m projected repeatSite)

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

/-- With one strict tetrahedral donor on each matched arm there is no
second hand to compare under Rule 4b. Equal hands give no descriptor;
opposite hands select the R arm, and the physical pairing gives seqCis
or seqTrans. This holds for any two orders and any measured coordinate table. -/
theorem ranked_against_single_donors (f : Frame) (x y : List Nat) (g : Geometry)
    (a b : RS) (cis : Bool) (hx : LocalizedGenericMarkedRecalculation.readback? g x = some a)
    (hy : LocalizedGenericMarkedRecalculation.readback? g y = some b) (hc : f.measure g = some cis) :
    (BondPlan.coupled f .ranked (.ordered [x] [y])).outcome? g =
      (if a = b then none else some (.enantiomorphicDoubleBond
        (if (a == .R) == cis then .seqCis else .seqTrans))) := by
  have choice (l r : RS) (geom : Geometry)
      (h : LocalizedGenericMarkedRecalculation.readback? geom x = some l)
      (k : LocalizedGenericMarkedRecalculation.readback? geom y = some r) :
      (RingAlkeneDonors.End.ordered [x] [y]).first? geom =
        (if l == r then none else some (l == .R)) := by
    cases l <;> cases r <;> simp [RingAlkeneDonors.End.first?,h,k] <;> rfl
  have hm := LocalizedGenericMarkedRecalculation.readback_mirror g x
  have km := LocalizedGenericMarkedRecalculation.readback_mirror g y
  rw [hx] at hm
  rw [hy] at km
  simp only [BondPlan.outcome?,choice _ _ _ hx hy,choice _ _ _ hm km,hc]
  cases a <;> cases b <;> cases cis <;> rfl

private theorem strandHands_mirror (g : Geometry) (orders : List (List Nat)) :
    orders.mapM (LocalizedGenericMarkedRecalculation.readback? (LocalizedGenericMarkedRecalculation.mirror g)) =
      (orders.mapM (LocalizedGenericMarkedRecalculation.readback? g)).map (List.map RS.swap) := by
  induction orders with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.mapM_cons,LocalizedGenericMarkedRecalculation.readback_mirror,ih]
    cases LocalizedGenericMarkedRecalculation.readback? g head <;>
      cases tail.mapM (LocalizedGenericMarkedRecalculation.readback? g) <;> rfl

private theorem strandWord_mirror (s : RS) (xs : List RS) :
    RingAlkeneDonors.pairWord s.swap (xs.map RS.swap) = RingAlkeneDonors.pairWord s xs := by
  induction xs with
  | nil => rfl
  | cons h t ih => cases h <;> cases s <;> simpa [RingAlkeneDonors.pairWord,RS.swap] using ih

/-- For a single ranked end opposite any ordered sequence of corresponding
strict donors, the first difference in like/unlike pairs gives ordinary E/Z.
On a complete Rule 4b tie the first hands give the sequence descriptor or a
tie. This law covers all strand lengths and all defined coordinate readings. -/
theorem ranked_against_donor_strands (f : Frame) (x y : List (List Nat)) (g : Geometry)
    (a b : RS) (xs ys : List RS) (cis : Bool)
    (hx : x.mapM (LocalizedGenericMarkedRecalculation.readback? g) = some (a::xs))
    (hy : y.mapM (LocalizedGenericMarkedRecalculation.readback? g) = some (b::ys)) (hc : f.measure g = some cis) :
    let c := compare (RingAlkeneDonors.pairWord a xs) (RingAlkeneDonors.pairWord b ys)
    (BondPlan.coupled f .ranked (.ordered x y)).outcome? g =
      (if c = .eq then
        (if a = b then none else some (.enantiomorphicDoubleBond
          (if (a == .R) == cis then .seqCis else .seqTrans)))
       else some (.alkene (if (c == .gt) == cis then .Z else .E))) := by
  have hm := strandHands_mirror g x
  have km := strandHands_mirror g y
  rw [hx] at hm
  rw [hy] at km
  simp only [Option.map_some,List.map_cons] at hm km
  have choice (geom : Geometry) (l r : RS) (ls rs : List RS)
      (h : x.mapM (LocalizedGenericMarkedRecalculation.readback? geom) = some (l::ls))
      (k : y.mapM (LocalizedGenericMarkedRecalculation.readback? geom) = some (r::rs)) :
      (RingAlkeneDonors.End.ordered x y).first? geom = RingAlkeneDonors.orderedFirst? l r ls rs := by
    simp [RingAlkeneDonors.End.first?,h,k]
  simp only [BondPlan.outcome?,choice _ _ _ _ _ hx hy,choice _ _ _ _ _ hm km,
    RingAlkeneDonors.orderedFirst?,strandWord_mirror,hc]
  cases compare (RingAlkeneDonors.pairWord a xs) (RingAlkeneDonors.pairWord b ys) <;>
    cases a <;> cases b <;> cases cis <;> rfl

private theorem coupled_ranked_swap (f : Frame) (e : RingAlkeneDonors.End) (g : Geometry) :
    (BondPlan.coupled f e .ranked).outcome? g = (BondPlan.coupled f .ranked e).outcome? g := by
  change RingAlkeneDonors.combine? (e.first? g) (some true) (e.first? _) (some true) (f.measure g) =
    RingAlkeneDonors.combine? (some true) (e.first? g) (some true) (e.first? _) (f.measure g)
  rcases e.first? g with _ | ⟨_ | _⟩ <;>
    rcases e.first? (LocalizedGenericMarkedRecalculation.mirror g) with _ | ⟨_ | _⟩ <;>
    rcases f.measure g with _ | ⟨_ | _⟩ <;> rfl

/-- When the return path visits the same donors in reverse order and
exchanges their hands, a palindrome gives a sequence descriptor. A reversed
and hand-exchanged palindrome is an exact tie. All other words give E/Z. -/
theorem rejoining_ring_word (f : Frame) (x y : List (List Nat)) (g : Geometry)
    (s t : RS) (xs ys : List RS) (cis : Bool) (reversePath : (s :: xs).reverse = t :: ys)
    (forward : x.mapM (LocalizedGenericMarkedRecalculation.readback? g) = some (s :: xs))
    (back : y.mapM (LocalizedGenericMarkedRecalculation.readback? g) = some ((t :: ys).map RS.swap))
    (face : f.measure g = some cis) :
    (BondPlan.coupled f (.ordered x y) .ranked).outcome? g =
      (if (s :: xs).reverse = s :: xs then some (.enantiomorphicDoubleBond
          (if (s == .R) == cis then .seqCis else .seqTrans))
       else if (s :: xs).reverse = (s :: xs).map RS.swap then none
       else some (.alkene (if (compare (RingAlkeneDonors.pairWord s xs)
         (RingAlkeneDonors.pairWord t ys) == .gt) == cis then .Z else .E))) := by
  rw [coupled_ranked_swap,ranked_against_donor_strands f x y g s t.swap xs (ys.map RS.swap) cis forward back face]
  rw [reversePath,RingAlkeneAuxiliary.strandWord_mirror]
  cases s <;> cases t <;> simp [RS.swap,RingAlkeneDonors.pairWord_complete] <;> rfl

/-- A word equal to its reversed, hand-swapped word has even length:
every R must have an S partner. -/
theorem even_of_reversed_swap {xs : List RS} (h : xs.reverse = xs.map RS.swap) : xs.length % 2 = 0 := by
  have counts := congrArg (List.count RS.R) h
  have complement (ys : List RS) : (ys.map RS.swap).count .R = ys.count .S := by
    induction ys with
    | nil => rfl
    | cons a ys ih => cases a <;> simp [RS.swap,ih]
  have total (ys : List RS) : ys.length = ys.count .R + ys.count .S := by
    induction ys with
    | nil => rfl
    | cons a ys ih => cases a <;> simp [ih] <;> omega
  rw [List.count_reverse,complement] at counts
  have := total xs
  omega
/-- The two lists visit the same physical tetrahedra in reverse order.
Only their first two priorities exchange. The opposite hand at each return
follows from signed volume, including when geometry is unavailable. -/
theorem reversed_frame_readback (g : Geometry) (frames : List (Nat × Nat × Nat × Nat)) :
    (frames.reverse.map (fun (a,b,c,d) => [b,a,c,d])).mapM (LocalizedGenericMarkedRecalculation.readback? g) =
      ((frames.map (fun (a,b,c,d) => [a,b,c,d])).mapM (LocalizedGenericMarkedRecalculation.readback? g)).map
        (fun hs => hs.reverse.map RS.swap) := by
  induction frames with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨a,b,c,d⟩ := head
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.mapM_append,List.mapM_cons,
      List.mapM_nil,ih,LocalizedMarkedTerminalGaugeSwap.readback_swap12 g a b c d]
    cases (rest.map (fun (a,b,c,d) => [a,b,c,d])).mapM (LocalizedGenericMarkedRecalculation.readback? g) <;>
      cases LocalizedGenericMarkedRecalculation.readback? g [a,b,c,d] <;> simp

/-- Defined geometry on a ring with an odd number of donors cannot give
a tie if the two frames at each shared atom exchange the incoming and
outgoing priorities. Only the forward hands and their order are supplied. -/
theorem rejoining_odd_assigned (f : Frame) (g : Geometry) (sites : List (Nat × Nat × Nat × Nat))
    (s : RS) (xs : List RS) (cis : Bool) (odd : (s :: xs).length % 2 = 1)
    (read : (sites.map (fun (a,b,c,d) => [a,b,c,d])).mapM (LocalizedGenericMarkedRecalculation.readback? g) =
      some (s :: xs)) (face : f.measure g = some cis) :
    ((BondPlan.coupled f (.ordered (sites.map (fun (a,b,c,d) => [a,b,c,d]))
      (sites.reverse.map (fun (a,b,c,d) => [b,a,c,d]))) .ranked).outcome? g).isSome = true := by
  have back := reversed_frame_readback g sites
  rw [read] at back
  simp only [Option.map_some] at back
  cases h : (s :: xs).reverse with
  | nil => have impossible := congrArg List.length h; simp at impossible
  | cons t ys =>
    rw [h] at back
    rw [rejoining_ring_word _ _ _ _ _ _ _ _ _ h read back face]
    have diff : (s :: xs).reverse ≠ (s :: xs).map RS.swap := by
      intro anti
      have := even_of_reversed_swap anti
      omega
    simp only [if_neg diff]
    split <;> rfl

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

private def donorPath? (m : RawMolecule) (p arm v : Nat) : Option (List Nat) := do
  let k ← RingMonoalkeneReport.key? m p arm
  let [(_,n)] := k.sourceOccurrences.filter (fun (_,n) => !n.forcedLeaf && n.atom == v) | none
  return n.history.reverse.tail

/-- One measured tetrahedron on a real path inside a detached arm. Its rays
must be distinguished before any donor hands are considered. -/
structure PositionedDonor (m : RawMolecule) (p arm : Nat) (core : RingCoreCopies.Edges)
    (tree : CanonicalSourceTree) where
  site : Nat
  path : List Nat
  order : List Nat
  occurrence : donorPath? m p arm site = some path
  invariant : ∀ chosen, chosen.Sublist core → projectedDonorOrder? m p path
    (RingCoreCopies.project (RingCoreCopies.joins core) (RingCoreCopies.joins chosen) tree) = some order

private def positionedDonor? (m : RawMolecule) (p arm : Nat) (core : RingCoreCopies.Edges)
    (tree : CanonicalSourceTree) (site : Nat) : Option (PositionedDonor m p arm core tree) := do
  let ⟨path,found⟩ ← (donorPath? m p arm site).attach
  let ⟨order,strict⟩ ← (RingCoreCopies.projectionConsensus? core tree (projectedDonorOrder? m p path)).attach
  return ⟨site,path,order,found,(RingCoreCopies.projectionConsensus_iff ..).mp strict⟩

/-- Order by ancestry, or by the verified physical ray order of a common
parent for two immediate sibling donors. Equivalent rays cannot acquire an
order from atom numbers or from their positions in the bond table. -/
private def donorPrecedes {m p arm core tree} (rows : List (PositionedDonor m p arm core tree))
    (a b : PositionedDonor m p arm core tree) : Bool :=
  decide (a.path <+: b.path ∧ a.path.length < b.path.length) ||
    rows.any fun parent => a.path == parent.path ++ [a.site] && b.path == parent.path ++ [b.site] &&
      parent.order.contains a.site && parent.order.contains b.site &&
      parent.order.idxOf a.site < parent.order.idxOf b.site

/-- Every active site is included and every pair has a proved relative
position. At a sibling fork the parent itself must have a constitutional
order surviving all copy choices. -/
structure DonorStrand (m : RawMolecule) (p arm : Nat) (support : List Nat)
    (core : RingCoreCopies.Edges) (tree : CanonicalSourceTree) where
  rows : List (PositionedDonor m p arm core tree)
  nonempty : rows ≠ []
  exhaustive : (rows.map (·.site)).Perm (support.filter (fun v => !decide (RingSharedArmRefusal.Inactive m v)))
  ordered : rows.Pairwise (fun a b => donorPrecedes rows a b = true)
  saturated : ∀ a ∈ support, ((m.writtenNeighbors a).all fun w => m.bondOrder a w == 1) = true

private def donorStrand? (m : RawMolecule) (p arm : Nat) (support : List Nat)
    (core : RingCoreCopies.Edges) (tree : CanonicalSourceTree) : Option (DonorStrand m p arm support core tree) := do
  let active := support.filter (fun v => !decide (RingSharedArmRefusal.Inactive m v))
  guard (!active.isEmpty)
  let donors ← active.mapM (positionedDonor? m p arm core tree)
  let rows := donors.mergeSort (donorPrecedes donors)
  if h : rows ≠ [] ∧ (rows.map (·.site)).Perm active ∧
      rows.Pairwise (fun a b => donorPrecedes rows a b = true) ∧
      ∀ a ∈ support, ((m.writtenNeighbors a).all fun w => m.bondOrder a w == 1) = true then
    return ⟨rows,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  none

theorem DonorStrand.covers {m p a support core tree} (s : DonorStrand m p a support core tree)
    (v : Nat) : v ∈ s.rows.map (·.site) ↔ v ∈ support ∧ ¬ RingSharedArmRefusal.Inactive m v := by
  simp [s.exhaustive.mem_iff]

/-- Every non-ancestral comparison in the admitted list is witnessed by a
shared parent's strictly ordered physical rays under every core projection. -/
theorem DonorStrand.sibling_witness {m p arm support core tree}
    (s : DonorStrand m p arm support core tree) {a b : PositionedDonor m p arm core tree}
    (before : [a,b].Sublist s.rows) (apart : ¬ a.path <+: b.path) :
    ∃ parent ∈ s.rows, a.path = parent.path ++ [a.site] ∧ b.path = parent.path ++ [b.site] ∧
      a.site ∈ parent.order ∧ b.site ∈ parent.order ∧ parent.order.idxOf a.site < parent.order.idxOf b.site ∧
      ∀ chosen, chosen.Sublist core → projectedDonorOrder? m p parent.path
        (RingCoreCopies.project (RingCoreCopies.joins core) (RingCoreCopies.joins chosen) tree) = some parent.order := by
  have pair := s.ordered.sublist before
  have h : donorPrecedes s.rows a b = true := (List.pairwise_cons.mp pair).1 b (by simp)
  simp [donorPrecedes,apart,List.any_eq_true,and_assoc] at h
  obtain ⟨parent,mem,pa,pb,ma,mb,lt⟩ := h
  exact ⟨parent,mem,pa,pb,ma,mb,lt,parent.invariant⟩

private def imageIn {m : RawMolecule} {p q : Nat} (arms : RingAlkenePendantExchange.Matched m p q)
    (a : Nat) := if h : a < m.atomCount then (arms.exchange ⟨a,h⟩).val else a

/-- The identical constitutional exchange must transport each entire
donor path and its ordered physical rays. Both strands use the same complete
occurrence tree and every projection of the target double bond. -/
structure MatchedDonorStrands (m : RawMolecule) (p q : Nat) where
  arms : RingAlkenePendantExchange.Matched m p q
  tree : CanonicalSourceTree
  rooted : coreTree? m p [(p,q)] = some tree
  left : DonorStrand m p arms.left arms.xs [(p,q)] tree
  right : DonorStrand m p arms.right arms.ys [(p,q)] tree
  transported : left.rows.map (fun d => (imageIn arms d.site,d.path.map (imageIn arms),d.order.map (imageIn arms))) =
    right.rows.map (fun d => (d.site,d.path,d.order))

def matchedDonorStrands? (m : RawMolecule) (p q : Nat) : Option (MatchedDonorStrands m p q) := do
  let arms ← RingAlkenePendantExchange.match? m p q
  let core := [(p,q)]
  let ⟨tree,rooted⟩ ← (coreTree? m p core).attach
  let x ← donorStrand? m p arms.left arms.xs core tree
  let y ← donorStrand? m p arms.right arms.ys core tree
  if h : x.rows.map (fun d => (imageIn arms d.site,d.path.map (imageIn arms),d.order.map (imageIn arms))) =
      y.rows.map (fun d => (d.site,d.path,d.order)) then
    return ⟨arms,tree,rooted,x,y,h⟩
  none

/-- A saturated carbon bearing two or three terminal donor groups with the
same elements. Isotopes can split the groups into different priorities.
With two groups the remaining outward ray must be H or a halogen. Each
donor has four different neighbouring elements and three terminal leaves. -/
private def terminalDonorFork (m : RawMolecule) (p v : Nat) : Bool := Id.run do
  let terminal := fun parent w => [1,9,17,35,53].contains (m.atomZAt w) &&
    m.writtenNeighbors w == [parent] && m.bondOrder parent w == 1
  let ns := m.writtenNeighbors v
  if m.atomZAt v != 6 || ns.length != 4 || !ns.contains p || !ns.all (fun w => m.bondOrder v w == 1) then
    return false
  let out := ns.erase p
  let (twigs,tips) := out.partition (fun w => m.atomZAt w == 6)
  if twigs.length < 2 || !tips.all (terminal v) then return false
  let signature := fun w => do
    let neighbors := m.writtenNeighbors w
    let leaves := neighbors.erase v
    guard (neighbors.contains v && leaves.length == 3 && decide (neighbors.map m.atomZAt).Nodup &&
      leaves.all (terminal w))
    return (leaves.map m.atomZAt).mergeSort
  let a :: others := twigs | return false
  let some first := signature a | return false
  return others.all (fun b => signature b == some first)

structure ForkTrees where
  first : Nat
  second : Nat
  left : RingAlkeneDonors.Tree
  right : RingAlkeneDonors.Tree
  deriving DecidableEq

/-- Compile two complete donor hierarchies, allowing the fork carbon to be
nonstereogenic or pseudoasymmetric according to its children's hands, or strictly chiral when isotope
substitution distinguishes every child ray. -/
private def forkTreesIn? (m : RawMolecule) (p q : Nat) (arms : RingAlkenePendantExchange.Matched m p q)
    (root projected : CanonicalSourceTree) : Option ForkTrees := do
  let silent : EdgeReader := fun _ _ _ => some none
  -- The hydrocarbon repetition shortcut groups by atomic number. Isotopes
  -- can break that equivalence. Let the full child profiles establish ties.
  let dynamic := fun (_ : CanonicalSourceTree) => false
  return ⟨arms.left,arms.right,← donorArm? m root projected silent arms.left dynamic,
    ← donorArm? m root projected silent arms.right dynamic⟩

def forkTrees? (m : RawMolecule) (p q : Nat) : Option ForkTrees := do
  guard (RingAlkeneConfiguration.supportedWithIsotopes m)
  let arms ← RingAlkenePendantExchange.match? m p q
  guard (terminalDonorFork m p arms.left && terminalDonorFork m p arms.right)
  let tree ← coreTree? m p [(p,q)]
  RingCoreCopies.projectionConsensus? [(p,q)] tree (forkTreesIn? m p q arms tree)

/-- Both copy policies must give the same two hierarchies. The active sites
may occupy equivalent sibling branches and the parent may acquire r/s. -/
theorem forkTrees_sound {m : RawMolecule} {p q : Nat} {plan : ForkTrees}
    (read : forkTrees? m p q = some plan) :
    ∃ (arms : RingAlkenePendantExchange.Matched m p q) (tree : CanonicalSourceTree),
      terminalDonorFork m p arms.left = true ∧ terminalDonorFork m p arms.right = true ∧
      coreTree? m p [(p,q)] = some tree ∧ ∀ chosen, chosen.Sublist [(p,q)] →
        forkTreesIn? m p q arms tree
          (RingCoreCopies.project (RingCoreCopies.joins [(p,q)]) (RingCoreCopies.joins chosen) tree) = some plan := by
  by_cases clean : RingAlkeneConfiguration.supportedWithIsotopes m = true
  · cases ha : RingAlkenePendantExchange.match? m p q with
    | none => simp [forkTrees?,clean,ha] at read
    | some arms =>
      by_cases h : terminalDonorFork m p arms.left = true ∧ terminalDonorFork m p arms.right = true
      · cases ht : coreTree? m p [(p,q)] with
        | none => simp [forkTrees?,clean,ha,ht] at read
        | some tree =>
          have all := (RingCoreCopies.projectionConsensus_iff [(p,q)] tree (forkTreesIn? m p q arms tree) plan).mp
            (by simpa [forkTrees?,clean,ha,h.1,h.2,ht] using read)
          exact ⟨arms,tree,h.1,h.2,rfl,all⟩
      · simp [forkTrees?,clean,ha,h] at read
  · simp [forkTrees?,clean] at read

/-- Nonterminal occurrences of potentially stereogenic atoms in sphere
order. The same physical atom may appear repeatedly with different histories. -/
private def activeOccurrences (m : RawMolecule) (k : RawMolecule.CanonicalBranchKey) :=
  k.sourceNodes.flatten.filter fun (_,n) => !n.forcedLeaf && !decide (RingSharedArmRefusal.Inactive m n.atom)

private def occurrenceOrder? (m : RawMolecule) (p q : Nat) (tree : CanonicalSourceTree)
    (entry : RawMolecule.CanonicalSourceEntry) := do
  let path := entry.2.history.reverse.tail
  guard (entry.2.history.reverse == p :: path && path.getLast? == some entry.2.atom)
  RingCoreCopies.projectionConsensus? [(p,q)] tree (projectedDonorOrder? m p path)

structure RingOccurrenceArm (m : RawMolecule) (p q arm : Nat) (tree : CanonicalSourceTree) where
  key : RawMolecule.CanonicalBranchKey
  compiled : RingMonoalkeneReport.key? m p arm = some key
  saturated : ∀ e ∈ key.sourceNodes.flatten, e.2.forcedLeaf = false →
    ((m.writtenNeighbors e.2.atom).all fun w => m.bondOrder e.2.atom w == 1) = true
  occupied : activeOccurrences m key ≠ []
  distinctSpheres : (activeOccurrences m key).Pairwise (fun a b => a.1.length < b.1.length)
  orders : List (List Nat)
  exhaustive : (activeOccurrences m key).mapM (occurrenceOrder? m p q tree) = some orders

private def ringOccurrenceArm? (m : RawMolecule) (p q arm : Nat) (tree : CanonicalSourceTree) :
    Option (RingOccurrenceArm m p q arm tree) := do
  let ⟨key,hk⟩ ← (RingMonoalkeneReport.key? m p arm).attach
  if h : (∀ e ∈ key.sourceNodes.flatten, e.2.forcedLeaf = false →
        ((m.writtenNeighbors e.2.atom).all fun w => m.bondOrder e.2.atom w == 1) = true) ∧
      activeOccurrences m key ≠ [] ∧ (activeOccurrences m key).Pairwise (fun a b => a.1.length < b.1.length) then
    let ⟨orders,all⟩ ← ((activeOccurrences m key).mapM (occurrenceOrder? m p q tree)).attach
    return ⟨key,hk,h.1,h.2.1,h.2.2,orders,all⟩
  none

/-- The occurrence addresses agree through Rule 4a. Each occupied sphere
contains exactly one chiral occurrence, strictly ranked before its hand is
read. Saturation excludes a hidden Rule 3 contributor. -/
structure RingOccurrencePair (m : RawMolecule) (p q : Nat) where
  first : Nat
  second : Nat
  incident : exterior? m p q = some (first,second)
  tree : CanonicalSourceTree
  rooted : coreTree? m p [(p,q)] = some tree
  left : RingOccurrenceArm m p q first tree
  right : RingOccurrenceArm m p q second tree
  constitution : RawMolecule.compareCanonicalBranchKeys left.key right.key = .eq
  addresses : (activeOccurrences m left.key).map Prod.fst = (activeOccurrences m right.key).map Prod.fst

def ringOccurrencePair? (m : RawMolecule) (p q : Nat) : Option (RingOccurrencePair m p q) := do
  let ⟨(a,b),incident⟩ ← (exterior? m p q).attach
  let ⟨tree,rooted⟩ ← (coreTree? m p [(p,q)]).attach
  let left ← ringOccurrenceArm? m p q a tree
  let right ← ringOccurrenceArm? m p q b tree
  if h : RawMolecule.compareCanonicalBranchKeys left.key right.key = .eq ∧
      (activeOccurrences m left.key).map Prod.fst = (activeOccurrences m right.key).map Prod.fst then
    return ⟨a,b,incident,tree,rooted,left,right,h.1,h.2⟩
  none

private theorem ringOccurrenceArm_exact {m p q arm tree} (a : RingOccurrenceArm m p q arm tree) :
    ringOccurrenceArm? m p q arm tree = some a := by
  obtain ⟨k,hk,sat,occupied,sparse,orders,all⟩ := a
  simp [ringOccurrenceArm?,Option.attach_eq_some _ ⟨_,hk⟩,occupied,sparse,
    Option.attach_eq_some _ ⟨_,all⟩]
  simpa using sat

/-- The executable recognizer accepts every pair meeting the occurrence
conditions, including pairs with overlapping physical supports. -/
theorem ringOccurrencePair_exact {m p q} (pair : RingOccurrencePair m p q) :
    ringOccurrencePair? m p q = some pair := by
  obtain ⟨a,b,incident,tree,rooted,left,right,tie,aligned⟩ := pair
  simp [ringOccurrencePair?,Option.attach_eq_some _ ⟨_,incident⟩,Option.attach_eq_some _ ⟨_,rooted⟩,
    ringOccurrenceArm_exact left,ringOccurrenceArm_exact right,tie,aligned]

/-- Every active occurrence contributes a frame computed in its own history,
under both treatments of the target double bond. -/
theorem RingOccurrenceArm.frame_at {m p q arm tree} (a : RingOccurrenceArm m p q arm tree)
    {entry : RawMolecule.CanonicalSourceEntry} (mem : entry ∈ activeOccurrences m a.key) :
    ∃ order ∈ a.orders, ∀ chosen, chosen.Sublist [(p,q)] →
      projectedDonorOrder? m p entry.2.history.reverse.tail
        (RingCoreCopies.project (RingCoreCopies.joins [(p,q)]) (RingCoreCopies.joins chosen) tree) = some order := by
  obtain ⟨order,found,rank⟩ := RingRetainedReferenceGroup.forInput a.exhaustive mem
  refine ⟨order,found,(RingCoreCopies.projectionConsensus_iff ..).mp ?_⟩
  unfold occurrenceOrder? at rank
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp rank
  exact read

/-- Every unresolved constitutional tie at a dependent donor must connect
two outgoing physical rays. Their child profiles have already been computed.
An incoming tie would require a new root and is left open. -/
private def saturatedSite? (m : RawMolecule) (p : Nat) (view t : CanonicalSourceTree) :
    Option RingAlkeneDonors.Site := do
  let n := source t
  if n.forcedLeaf || decide (RingSharedArmRefusal.Inactive m n.atom) then return .absent
  let rays ← donorRays? m p n.history.reverse.tail view
  if let some order := strictDonorOrder? m rays then return .fixed order
  let outgoing := (children t).map fun child => (source child).atom
  let ranked ← rays.mapM fun a => do
    let index := outgoing.idxOf? a.atom
    let row ← rays.mapM fun b => do
      if a.atom == b.atom then return Ordering.eq
      if donorRayBefore m a b then return Ordering.gt
      if donorRayBefore m b a then return Ordering.lt
      guard (RawMolecule.compareCanonicalBranchKeys a.key b.key == .eq &&
        index.isSome && (outgoing.idxOf? b.atom).isSome)
      return Ordering.eq
    return (⟨a.atom,row.count .gt,index⟩ : RingAlkeneDonors.Ray)
  return .dependent ranked

private def saturatedArmKey? (m : RawMolecule) (p a : Nat) := do
  let key ← RingMonoalkeneReport.key? m p a
  guard (key.sourceNodes.flatten.all fun (_,n) => n.forcedLeaf ||
    (m.writtenNeighbors n.atom).all fun w => m.bondOrder n.atom w == 1)
  return key

private def saturatedTreesIn? (m : RawMolecule) (p a b : Nat) (view : CanonicalSourceTree) :
    Option ForkTrees := do
  let compile := fun v => compileDonorArm? m view (fun _ _ _ => some none) v
    (fun t _ => saturatedSite? m p view t)
  return ⟨a,b,← compile a,← compile b⟩

/-- Occurrence hierarchy for constitutionally tied saturated arms. Histories
separate the two visits to the same physical donor. Any number of child
occurrences may contribute at one sphere. -/
def saturatedRingTrees? (m : RawMolecule) (p q : Nat) : Option ForkTrees := do
  guard (RingAlkeneConfiguration.supportedWithIsotopes m)
  let (a,b) ← exterior? m p q
  let l ← saturatedArmKey? m p a
  let r ← saturatedArmKey? m p b
  guard (RawMolecule.compareCanonicalBranchKeys l r == .eq)
  let root ← coreTree? m p [(p,q)]
  RingCoreCopies.projectionConsensus? [(p,q)] root (saturatedTreesIn? m p a b)

/-- These graph and occurrence conditions are necessary and sufficient for
the hierarchy recognizer. Both projections must produce the same complete
pair of donor trees, including every dependent frame. -/
theorem saturatedRingTrees_iff (m : RawMolecule) (p q : Nat) (pair : ForkTrees) :
    saturatedRingTrees? m p q = some pair ↔
    RingAlkeneConfiguration.supportedWithIsotopes m = true ∧ ∃ a b l r root,
      exterior? m p q = some (a,b) ∧ saturatedArmKey? m p a = some l ∧
      saturatedArmKey? m p b = some r ∧ RawMolecule.compareCanonicalBranchKeys l r = .eq ∧
      coreTree? m p [(p,q)] = some root ∧ ∀ chosen, chosen.Sublist [(p,q)] →
        saturatedTreesIn? m p a b
          (RingCoreCopies.project (RingCoreCopies.joins [(p,q)]) (RingCoreCopies.joins chosen) root) = some pair := by
  cases ok : RingAlkeneConfiguration.supportedWithIsotopes m <;>
    cases ends : exterior? m p q with
    | none => simp [saturatedRingTrees?,ok,ends]
    | some e =>
      obtain ⟨a,b⟩ := e
      cases hl : saturatedArmKey? m p a <;> cases hr : saturatedArmKey? m p b <;>
        simp [saturatedRingTrees?,ok,ends,hl,hr,Option.bind_eq_some_iff,
          RingCoreCopies.projectionConsensus_iff,and_assoc]

private def saturatedEnd? (m : RawMolecule) (p q : Nat) : Option EndPlan := do
  let pair ← saturatedRingTrees? m p q
  return .multiple pair.first pair.second (m.atomCount+2) pair.left pair.right

/-- At a constitutionally tied end, a checked exchange can identify one
strict tetrahedral frame in each saturated pendant at any depth. Only the
two measured hands remain after every other local site is certified inactive. -/
private def earlierDonorEnd? (m : RawMolecule) (read : Frame → Option Bool) (p q : Nat) : Option EndPlan := do
  if let some rank := certainEndPriority? m read p q then return .ranked rank.senior rank.junior
  if let some pair := RingAlkenePendantExchange.donorPair? (RingAlkenePendantExchange.commonMassSpellings m) p q then
    return .ordered pair.arms.left pair.arms.right [pair.first.frame.order] [pair.second.frame.order]
  if let some ds := matchedDonorStrands? (RingAlkenePendantExchange.commonMassSpellings m) p q then
    return .ordered ds.arms.left ds.arms.right (ds.left.rows.map (·.order)) (ds.right.rows.map (·.order))
  if let some fork := forkTrees? m p q then
    return .multiple fork.first fork.second (m.atomCount+2) fork.left fork.right
  if let some pair := ringOccurrencePair? m p q then
    return .ordered pair.first pair.second pair.left.orders pair.right.orders
  -- The older occurrence reader also admits direct donors when equivalent
  -- isotope spellings prevent an atom-record-preserving exchange.
  let (a,b) ← exterior? m p q
  let direct := fun v =>
    let ns := m.writtenNeighbors v
    m.atomZAt v == 6 && ns.length == 4 && ns.contains p &&
      ns.all (fun w => m.bondOrder v w == 1) && decide (ns.map m.atomZAt).Nodup &&
      (ns.erase p).all (fun w => m.writtenNeighbors w == [v])
  guard (direct a && direct b)
  planEnd? m read p q

private def pendantDonorEnd? (m : RawMolecule) (read : Frame → Option Bool) (p q : Nat) : Option EndPlan :=
  (earlierDonorEnd? m read p q).orElse fun _ => saturatedEnd? m p q

def bondPlan? (m : RawMolecule) (readings : Readings) (i j : Nat) : Option BondPlan := do
  let plainHydrocarbon := m.atoms.all (fun a =>
    (a.element == .C || a.element == .H) && a.isotope?.isNone)
  if let some result := fromReadings? m readings i j then return .ordinary result.ez
  let p := min i j
  let q := max i j
  guard (RingAlkeneConfiguration.supportedWithIsotopes m &&
    m.bondOrder p q == 2 && readings.map Prod.fst == frames m)
  let read := lookup (readings.flatMap fun (f,v) => f.expand v)
  let endAt := if plainHydrocarbon then
    fun a b => (planEnd? m read a b).orElse fun _ => saturatedEnd? m a b
    else pendantDonorEnd? m read
  assembleEnds? read p q (← endAt p q) (← endAt q p)

/-- The production planner uses exactly the two certified physical orders
when one end is ranked earlier and the other contains a corresponding
isolated donor pair. Atom indices in this statement are in axis order. -/
theorem bondPlan_ranked_against_pendants (m : RawMolecule) (table : Readings) (i j : Nat)
    (ij : i ≤ j) (rank : Rank) (pair : RingAlkenePendantExchange.DonorPair (RingAlkenePendantExchange.commonMassSpellings m) j i)
    (hetero : m.atoms.all (fun a => (a.element == .C || a.element == .H) && a.isotope?.isNone) = false)
    (supported : RingAlkeneConfiguration.supportedWithIsotopes m = true)
    (dbl : m.bondOrder i j = 2) (framesOK : table.map Prod.fst = frames m)
    (ordinary : fromReadings? m table i j = none)
    (left : certainEndPriority? m (lookup (table.flatMap fun (f,v) => f.expand v)) i j = some rank)
    (right : certainEndPriority? m (lookup (table.flatMap fun (f,v) => f.expand v)) j i = none)
    (matched : RingAlkenePendantExchange.donorPair? (RingAlkenePendantExchange.commonMassSpellings m) j i = some pair) :
    bondPlan? m table i j = some (.coupled ⟨i,j,rank.senior,rank.junior,pair.arms.left,pair.arms.right⟩
      .ranked (.ordered [pair.first.frame.order] [pair.second.frame.order])) := by
  let read := lookup (table.flatMap fun (f,v) => f.expand v)
  have l : pendantDonorEnd? m read i j = some (.ranked rank.senior rank.junior) := by
    simp [pendantDonorEnd?,earlierDonorEnd?,read,left]
  have r : pendantDonorEnd? m read j i = some (.ordered pair.arms.left pair.arms.right
      [pair.first.frame.order] [pair.second.frame.order]) := by
    simp [pendantDonorEnd?,earlierDonorEnd?,read,right,matched]
  simp [bondPlan?,ordinary,min_eq_left ij,max_eq_right ij,supported,dbl,framesOK,hetero,
    show lookup (table.flatMap fun (f,v) => f.expand v) = read from rfl,l,r,assembleEnds?,EndPlan.selection]

/-- Production certificate for one earlier-ranked endpoint opposite any
accepted pair of isotope-ranked donor strands. -/
theorem bondPlan_ranked_against_strands (m : RawMolecule) (table : Readings) (i j : Nat)
    (ij : i ≤ j) (rank : Rank) (ds : MatchedDonorStrands (RingAlkenePendantExchange.commonMassSpellings m) j i)
    (hetero : m.atoms.all (fun a => (a.element == .C || a.element == .H) && a.isotope?.isNone) = false)
    (supported : RingAlkeneConfiguration.supportedWithIsotopes m = true)
    (dbl : m.bondOrder i j = 2) (framesOK : table.map Prod.fst = frames m)
    (ordinary : fromReadings? m table i j = none)
    (left : certainEndPriority? m (lookup (table.flatMap fun (f,v) => f.expand v)) i j = some rank)
    (right : certainEndPriority? m (lookup (table.flatMap fun (f,v) => f.expand v)) j i = none)
    (localPair : RingAlkenePendantExchange.donorPair? (RingAlkenePendantExchange.commonMassSpellings m) j i = none)
    (matched : matchedDonorStrands? (RingAlkenePendantExchange.commonMassSpellings m) j i = some ds) :
    bondPlan? m table i j = some (.coupled ⟨i,j,rank.senior,rank.junior,ds.arms.left,ds.arms.right⟩
      .ranked (.ordered (ds.left.rows.map (·.order)) (ds.right.rows.map (·.order)))) := by
  let read := lookup (table.flatMap fun (f,v) => f.expand v)
  have l : pendantDonorEnd? m read i j = some (.ranked rank.senior rank.junior) := by
    simp [pendantDonorEnd?,earlierDonorEnd?,read,left]
  have r : pendantDonorEnd? m read j i = some (.ordered ds.arms.left ds.arms.right
      (ds.left.rows.map (·.order)) (ds.right.rows.map (·.order))) := by
    simp [pendantDonorEnd?,earlierDonorEnd?,read,right,localPair,matched]
  simp [bondPlan?,ordinary,min_eq_left ij,max_eq_right ij,supported,dbl,framesOK,hetero,
    show lookup (table.flatMap fun (f,v) => f.expand v) = read from rfl,l,r,assembleEnds?,EndPlan.selection]


theorem bondPlan_ranked_against_forks (m : RawMolecule) (table : Readings) (i j : Nat)
    (ij : i ≤ j) (rank : Rank) (fork : ForkTrees)
    (hetero : m.atoms.all (fun a => (a.element == .C || a.element == .H) && a.isotope?.isNone) = false)
    (supported : RingAlkeneConfiguration.supportedWithIsotopes m = true)
    (dbl : m.bondOrder i j = 2) (framesOK : table.map Prod.fst = frames m)
    (ordinary : fromReadings? m table i j = none)
    (left : certainEndPriority? m (lookup (table.flatMap fun (f,v) => f.expand v)) i j = some rank)
    (right : certainEndPriority? m (lookup (table.flatMap fun (f,v) => f.expand v)) j i = none)
    (localPair : RingAlkenePendantExchange.donorPair? (RingAlkenePendantExchange.commonMassSpellings m) j i = none)
    (strand : matchedDonorStrands? (RingAlkenePendantExchange.commonMassSpellings m) j i = none)
    (matched : forkTrees? m j i = some fork) :
    bondPlan? m table i j = some (.coupled ⟨i,j,rank.senior,rank.junior,fork.first,fork.second⟩
      .ranked (.donors (m.atomCount+2) fork.left fork.right)) := by
  let read := lookup (table.flatMap fun (f,v) => f.expand v)
  have l : pendantDonorEnd? m read i j = some (.ranked rank.senior rank.junior) := by
    simp [pendantDonorEnd?,earlierDonorEnd?,read,left]
  have r : pendantDonorEnd? m read j i = some (.multiple fork.first fork.second (m.atomCount+2) fork.left fork.right) := by
    simp [pendantDonorEnd?,earlierDonorEnd?,read,right,localPair,strand,matched]
  simp [bondPlan?,ordinary,min_eq_left ij,max_eq_right ij,supported,dbl,framesOK,hetero,
    show lookup (table.flatMap fun (f,v) => f.expand v) = read from rfl,l,r,assembleEnds?,EndPlan.selection]




theorem bondPlan_rejoining_ring (m : RawMolecule) (table : Readings) (p q : Nat) (pq : p ≤ q)
    (pair : RingOccurrencePair m p q) (rank : Rank)
    (hetero : m.atoms.all (fun a => (a.element == .C || a.element == .H) && a.isotope?.isNone) = false)
    (supported : RingAlkeneConfiguration.supportedWithIsotopes m = true)
    (dbl : m.bondOrder p q = 2) (framesOK : table.map Prod.fst = frames m)
    (ordinary : fromReadings? m table p q = none)
    (left : certainEndPriority? m (lookup (table.flatMap fun (f,v) => f.expand v)) p q = none)
    (right : certainEndPriority? m (lookup (table.flatMap fun (f,v) => f.expand v)) q p = some rank)
    (localPair : RingAlkenePendantExchange.donorPair? (RingAlkenePendantExchange.commonMassSpellings m) p q = none)
    (strand : matchedDonorStrands? (RingAlkenePendantExchange.commonMassSpellings m) p q = none)
    (fork : forkTrees? m p q = none) (returned : ringOccurrencePair? m p q = some pair) :
    bondPlan? m table p q = some (.coupled ⟨p,q,pair.first,pair.second,rank.senior,rank.junior⟩
      (.ordered pair.left.orders pair.right.orders) .ranked) := by
  let read := lookup (table.flatMap fun (f,v) => f.expand v)
  have l : pendantDonorEnd? m read p q = some (.ordered pair.first pair.second pair.left.orders pair.right.orders) := by
    simp [pendantDonorEnd?,earlierDonorEnd?,read,left,localPair,strand,fork,returned]
  have r : pendantDonorEnd? m read q p = some (.ranked rank.senior rank.junior) := by
    simp [pendantDonorEnd?,earlierDonorEnd?,read,right]
  simp [bondPlan?,ordinary,min_eq_left pq,max_eq_right pq,supported,dbl,framesOK,hetero,
    show lookup (table.flatMap fun (f,v) => f.expand v) = read from rfl,l,r,assembleEnds?,EndPlan.selection]

/-- Once the earlier public comparisons have been exhausted at one end,
a saturated hierarchy is sufficient at that end against an ordinary rank
at the other. Each prerequisite can be certified independently. -/
theorem bondPlan_of_saturated (m : RawMolecule) (table : Readings) (p q : Nat) (pq : p ≤ q)
    (pair : ForkTrees) (rank : Rank)
    (hetero : m.atoms.all (fun a => (a.element == .C || a.element == .H) && a.isotope?.isNone) = false)
    (supported : RingAlkeneConfiguration.supportedWithIsotopes m = true)
    (dbl : m.bondOrder p q = 2) (framesOK : table.map Prod.fst = frames m)
    (ordinary : fromReadings? m table p q = none)
    (left : earlierDonorEnd? m (lookup (table.flatMap fun (f,v) => f.expand v)) p q = none)
    (right : certainEndPriority? m (lookup (table.flatMap fun (f,v) => f.expand v)) q p = some rank)
    (shape : saturatedRingTrees? m p q = some pair) :
    bondPlan? m table p q = some (.coupled ⟨p,q,pair.first,pair.second,rank.senior,rank.junior⟩
      (.donors (m.atomCount+2) pair.left pair.right) .ranked) := by
  let read := lookup (table.flatMap fun (f,v) => f.expand v)
  have l : pendantDonorEnd? m read p q =
      some (.multiple pair.first pair.second (m.atomCount+2) pair.left pair.right) := by
    simp [pendantDonorEnd?,read,left,saturatedEnd?,shape]
  have r : pendantDonorEnd? m read q p = some (.ranked rank.senior rank.junior) := by
    simp [pendantDonorEnd?,earlierDonorEnd?,read,right]
  simp [bondPlan?,ordinary,min_eq_left pq,max_eq_right pq,supported,dbl,framesOK,hetero,
    show lookup (table.flatMap fun (f,v) => f.expand v) = read from rfl,l,r,assembleEnds?,EndPlan.selection]

/-- Coordinate reader for ordinary and enantiomorphic double bonds, including
interacting tetrahedral donors at either or both endpoints. -/
def stereoFromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option StereoOutcome := do
  guard (g.positions.length == m.atomCount)
  let geom := fun v => g.positions[v]?
  let plan ← bondPlan? m ((frames m).map fun f => (f,f.measure geom)) i j
  plan.outcome? geom

def Report.outcome (r : Report) : StereoOutcome :=
  match r.ez with
  | .E => .alkene .E
  | .Z => .alkene .Z

/-- Complete transfer from sparse hand readings to the public molecular
descriptor. Both the first rule and its sign may be obtained without
specifying coordinates at any unrelated atom. -/
theorem stereoFromRaw_of_hands (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat)
    (f : Frame) (d : Nat) (x y : RingAlkeneDonors.Tree) (hands : RingAlkeneDonors.Hands)
    (k km : RingRetainedStereoDecision.Result) (cis : Bool)
    (size : g.positions.length = m.atomCount)
    (planned : bondPlan? m ((frames m).map fun t => (t,t.measure (fun a => g.positions[a]?))) i j =
      some (.coupled f (.donors d x y) .ranked))
    (face : f.measure (fun a => g.positions[a]?) = some cis)
    (realizes : ∀ a b, hands a = some b → LocalizedGenericMarkedRecalculation.readback? (fun v => g.positions[v]?) a = some b)
    (read : RingAlkeneDonors.compareHands? d x y hands = some k)
    (reflected : RingAlkeneDonors.compareHands? d x y (fun a => (hands a).map RS.swap) = some km) :
    let winner := fun (s : Int) => if s = 0 then none else some (decide (s > 0))
    stereoFromRaw? m g i j =
      RingAlkeneDonors.combine? (winner k.score) (some true) (winner km.score) (some true) (some cis) := by
  let geom : Geometry := fun a => g.positions[a]?
  have mirrorRealizes (a : List Nat) (b : RS) (entry : (hands a).map RS.swap = some b) :
      LocalizedGenericMarkedRecalculation.readback? (LocalizedGenericMarkedRecalculation.mirror geom) a = some b := by
    obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp entry
    rw [LocalizedGenericMarkedRecalculation.readback_mirror,realizes a u h]; rfl
  have now := RingAlkeneDonors.compareHands_realized geom realizes read
  have later := RingAlkeneDonors.compareHands_realized (LocalizedGenericMarkedRecalculation.mirror geom)
    mirrorRealizes reflected
  dsimp only [geom] at now later
  by_cases a : k.score = 0 <;> by_cases b : km.score = 0 <;>
    simp [stereoFromRaw?,size,planned,BondPlan.outcome?,RingAlkeneDonors.End.first?,now,later,face,a,b]

/-- A successful ordinary Rule 3 report takes precedence over any
tetrahedral-donor comparison for every graph and coordinate table. -/
theorem stereoFromRaw_of_report (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat)
    (r : Report) (success : fromRaw? m g i j = some r) :
    stereoFromRaw? m g i j = some r.outcome := by
  by_cases size : g.positions.length = m.atomCount
  · simp [fromRaw?,size] at success
    cases h : r.ez <;> simp [stereoFromRaw?,size,bondPlan?,success,BondPlan.outcome?,Report.outcome,h]
  · simp [fromRaw?,size,guard] at success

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

assert_kernel_only endPriority_ignores_nonstereogenic
assert_kernel_only certainEndPriority_iff
assert_kernel_only certainEndPriority_independent
assert_kernel_only unresolved_failed
assert_kernel_only bondPlan_ranked_against_pendants
assert_kernel_only bondPlan_ranked_against_strands
assert_kernel_only bondPlan_ranked_against_forks
assert_kernel_only bondPlan_rejoining_ring
assert_kernel_only rejoining_ring_word
assert_kernel_only reversed_frame_readback
assert_kernel_only even_of_reversed_swap
assert_kernel_only rejoining_odd_assigned
assert_kernel_only donorHead_ring_iff
assert_kernel_only stereoFromRaw_of_hands
assert_kernel_only bondPlan_of_saturated
assert_kernel_only saturatedRingTrees_iff
assert_kernel_only ringOccurrencePair_exact
assert_kernel_only RingOccurrenceArm.frame_at
assert_kernel_only forkTrees_sound
assert_kernel_only ranked_against_donor_strands
assert_kernel_only DonorStrand.sibling_witness
assert_kernel_only DonorStrand.covers
assert_kernel_only donorRayBefore_constitution
assert_kernel_only donorRayBefore_iff
assert_kernel_only projectedDonorOrder_sound
assert_kernel_only invariantDonorOrder_iff
assert_kernel_only ranked_against_single_donors
assert_kernel_only fromPartialReadings_iff
assert_kernel_only stereoFromRaw_of_report
assert_kernel_only terminalPair_exchange
assert_kernel_only observer_of_nonstereogenicBond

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
