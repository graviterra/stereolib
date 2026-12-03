import TetraStereo.Engine.RingAlkeneLocality
import TetraStereo.OneCenter.LocalizedEvenCumuleneAxialDescriptor

/-! Copy conventions on the actual occurrences of a specified stereogenic core.
A physical bond can occur both on a core path and after departure via a ligand. -/
namespace TetraStereo.Engine.RingCoreCopies
open OneCenter
open RawMolecule (CanonicalSourceTree CanonicalSourceForest CanonicalBranchNode)
abbrev Edges := List (Nat × Nat)

def joins (edges : Edges) (a b : Nat) : Bool :=
  edges.any fun (x,y) => (x == a && y == b) || (x == b && y == a)

/-- Materialize occurrence topology before orienting any ligand comparison.
The comparison may begin at a six-coordinate focus. The five-child bound
for a nonroot branch therefore cannot be applied to this root. A truncated
nonterminal gives no tree. -/
def occurrenceTree? (m : RawMolecule) : Nat → CanonicalBranchNode → Option CanonicalSourceTree
  | 0,n => if m.canonicalTerminal n then some (.node n .nil) else none
  | d+1,n => do
    let cs ← (m.canonicalChildren n).mapM (occurrenceTree? m d)
    return .node n (.ofList cs)

/-- Inside the core, a pi copy can accompany either a fresh real edge or the
edge just traversed in reverse. A copy accompanying a ring closure remains.
On departure from the core the whole exterior subtree is retained verbatim. -/
def projectForest (inside once : Nat → Nat → Bool) (p : CanonicalBranchNode) :
    CanonicalSourceForest → CanonicalSourceForest
  | .nil => .nil
  | .cons (.node n kids) tail =>
    let rest := projectForest inside once p tail
    if !inside p.atom n.atom then .cons (.node n kids) rest else
    match n.provenance with
    | .multipleBondDuplicate _ =>
      if once p.atom n.atom && (n.atom == p.parent || !p.history.contains n.atom) then rest
      else .cons (.node n kids) rest
    | .realAtom => .cons (.node n (projectForest inside once n kids)) rest
    | _ => .cons (.node n kids) rest

def project (inside once : Nat → Nat → Bool) : CanonicalSourceTree → CanonicalSourceTree
  | .node n kids => .node n (projectForest inside once n kids)

theorem exterior_preserved (inside once : Nat → Nat → Bool) (p n : CanonicalBranchNode)
    (kids tail : CanonicalSourceForest) (outside : inside p.atom n.atom = false) :
    projectForest inside once p (.cons (.node n kids) tail) =
      .cons (.node n kids) (projectForest inside once p tail) := by
  simp [projectForest,outside]

theorem ring_duplicate_preserved (inside once : Nat → Nat → Bool) (p n : CanonicalBranchNode)
    (kids tail : CanonicalSourceForest) (tag : n.provenance = .ringDuplicate k) :
    projectForest inside once p (.cons (.node n kids) tail) =
      .cons (.node n kids) (projectForest inside once p tail) := by
  cases h : inside p.atom n.atom <;> simp [projectForest,h,tag]

/-- A duplicate of an ordinary interior C=C survives from either direction,
with its original provenance and children, whenever its bond is distinct
from the two selected terminal bonds. -/
theorem interior_duplicate_preserved (axis : Edges) (first last : Nat × Nat)
    (p n : CanonicalBranchNode) (kids tail : CanonicalSourceForest)
    (tag : n.provenance = .multipleBondDuplicate k)
    (interior : joins [first,last] p.atom n.atom = false) :
    projectForest (joins axis) (joins [first,last]) p (.cons (.node n kids) tail) =
      .cons (.node n kids) (projectForest (joins axis) (joins [first,last]) p tail) := by
  cases h : joins axis p.atom n.atom <;> simp [projectForest,h,tag,interior]

def exterior (inside : Nat → Nat → Bool) (p : CanonicalBranchNode) (cs : CanonicalSourceForest) :=
  cs.toList.filter fun (.node n _) => !inside p.atom n.atom

/-- The complete exterior forest, including its order and original source
histories, is identical under every choice of internal copy pairs. -/
theorem exterior_forest (inside once : Nat → Nat → Bool) (p : CanonicalBranchNode)
    (cs : CanonicalSourceForest) :
    exterior inside p (projectForest inside once p cs) = exterior inside p cs := by
  cases cs with
  | nil => rfl
  | cons t rest =>
    have ih := exterior_forest inside once p rest
    unfold exterior at ih ⊢
    cases t with
    | node n kids =>
      cases h : inside p.atom n.atom <;> cases tag : n.provenance <;>
        simp [projectForest,h,tag,CanonicalSourceForest.toList,ih]
      split <;> simp [CanonicalSourceForest.toList,h,ih]
termination_by sizeOf cs

private theorem empty_forest (once : Nat → Nat → Bool) (n : CanonicalBranchNode)
    (cs : CanonicalSourceForest) : projectForest (joins []) once n cs = cs := by
  cases cs with
  | nil => rfl
  | cons t rest =>
    cases t with
    | node child kids => simp [projectForest,joins,empty_forest once n rest]
termination_by sizeOf cs

/-- A one-atom core has no internal bond. Every occurrence and every
downstream reading is preserved for every coordinate or descriptor family. -/
theorem point_core (once : Nat → Nat → Bool) (t : CanonicalSourceTree) :
    project (joins []) once t = t := by
  cases t with
  | node n cs => exact congrArg (CanonicalSourceTree.node n) (empty_forest once n cs)

/- Rebuild the constitutional keys after changing orientation. In particular,
multiple-bond duplicates keep their authoritative (possibly fractional) labels. -/
mutual
  def rayKey? (m : RawMolecule) : CanonicalSourceTree → Option RawMolecule.CanonicalBranchKey
    | .node n kids => do
      let root ← m.canonicalRootKeyAuthoritative? n true
      let sorted ← RawMolecule.sortCanonicalKeys? (← forestKeys? m kids)
      return RawMolecule.assembleCanonicalBranchKey root sorted
  def forestKeys? (m : RawMolecule) : CanonicalSourceForest → Option (List RawMolecule.CanonicalBranchKey)
    | .nil => some []
    | .cons t ts => do return (← rayKey? m t) :: (← forestKeys? m ts)
end

/-- Search subsets depth-first, stopping at the first failure without
materializing an exponential list of choices. -/
private def everyChoice : Edges → (Edges → Bool) → Bool
  | [],test => test []
  | e::es,test => everyChoice es test && everyChoice es (fun rest => test (e::rest))

private theorem everyChoice_iff (edges : Edges) (test : Edges → Bool) :
    everyChoice edges test = true ↔ ∀ chosen, chosen.Sublist edges → test chosen = true := by
  induction edges generalizing test with
  | nil => simp [everyChoice]
  | cons e es ih =>
    simp only [everyChoice,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨keep,drop⟩ chosen sub
      rcases List.sublist_cons_iff.mp sub with h | ⟨xs,rfl,h⟩
      · exact keep _ h
      · exact drop _ h
    · intro h
      exact ⟨fun _ sub => h _ (sub.cons _),fun _ sub => h _ (sub.cons₂ _)⟩

/-- A result is certified only when every per-edge decision gives that same
successful reading. The empty subset retains all internal copies. -/
def consensus? {α : Type} [DecidableEq α] (edges : Edges) (read : Edges → Option α) : Option α := do
  let x ← read []
  guard (everyChoice edges fun chosen => read chosen == some x)
  return x

theorem consensus_iff {α : Type} [DecidableEq α] (edges : Edges) (read : Edges → Option α) (x : α) :
    consensus? edges read = some x ↔ ∀ chosen, chosen.Sublist edges → read chosen = some x := by
  constructor
  · intro h
    unfold consensus? at h
    cases e : read [] with
    | none => simp [e] at h
    | some y =>
      by_cases all : everyChoice edges (fun chosen => read chosen == some y) = true
      · have eq : y = x := by simpa [e,all] using h
        subst x
        exact fun chosen sub => beq_iff_eq.mp ((everyChoice_iff ..).mp all chosen sub)
      · simp [e,all] at h
  · intro h
    have all : everyChoice edges (fun chosen => read chosen == some x) = true := by
      apply (everyChoice_iff ..).mpr
      intro chosen sub
      simp [h chosen sub]
    simp [consensus?,h [] (List.nil_sublist _),all]

private theorem joins_iff (edges : Edges) (a b : Nat) :
    joins edges a b = true ↔ (a,b) ∈ edges ∨ (b,a) ∈ edges := by
  induction edges with
  | nil => simp [joins]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    change (((x == a && y == b) || (x == b && y == a)) || joins es a b) = true ↔ _
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ih,List.mem_cons,Prod.mk.injEq]
    grind

/-- Only these physical bonds have a removable duplicate in a reachable core
occurrence. Exterior paths and duplicate nodes are already terminal for projection. -/
def removableForest (inside : Nat → Nat → Bool) (p : CanonicalBranchNode) :
    CanonicalSourceForest → Edges
  | .nil => []
  | .cons (.node n kids) tail =>
    let rest := removableForest inside p tail
    if !inside p.atom n.atom then rest else
    match n.provenance with
    | .multipleBondDuplicate _ =>
      if n.atom == p.parent || !p.history.contains n.atom then (p.atom,n.atom) :: rest else rest
    | .realAtom => removableForest inside n kids ++ rest
    | _ => rest

private theorem projection_congr (inside f g : Nat → Nat → Bool) (p : CanonicalBranchNode)
    (cs : CanonicalSourceForest)
    (agree : ∀ e ∈ removableForest inside p cs, f e.1 e.2 = g e.1 e.2) :
    projectForest inside f p cs = projectForest inside g p cs := by
  cases cs with
  | nil => rfl
  | cons t tail =>
    cases t with
    | node n kids =>
      cases k : inside p.atom n.atom <;> cases tag : n.provenance <;>
        simp only [removableForest,k,tag,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] at agree <;>
        simp only [projectForest,k,tag,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false]
      all_goals try exact congrArg _ (projection_congr inside f g p tail agree)
      · rw [projection_congr inside f g n kids (fun e he => agree e (List.mem_append_left _ he)),
            projection_congr inside f g p tail (fun e he => agree e (List.mem_append_right _ he))]
      · cases choice : (n.atom == p.parent || !p.history.contains n.atom) <;> simp only [choice,Bool.false_eq_true,if_true,if_false,Bool.and_true,Bool.and_false] at agree ⊢
        · exact congrArg _ (projection_congr inside f g p tail agree)
        · rw [agree _ List.mem_cons_self,projection_congr inside f g p tail (fun e he => agree e (List.mem_cons_of_mem _ he))]
termination_by sizeOf cs

/-- The scaffold controls traversal; only its removable bonds need choices. -/
def removableBonds (core : Edges) (tree : CanonicalSourceTree) : Edges :=
  match tree with
  | .node n cs => removableForest (joins core) n cs

private def touches (support : Edges) (e : Nat × Nat) := joins support e.1 e.2

/-- Restricting any policy to the removable bonds gives exactly the same
ordered occurrence tree, including all exterior returns and their provenance. -/
theorem project_restrict (core chosen : Edges) (tree : CanonicalSourceTree) :
    project (joins core) (joins (chosen.filter (touches (removableBonds core tree)))) tree =
      project (joins core) (joins chosen) tree := by
  cases tree with
  | node n cs =>
    apply congrArg (CanonicalSourceTree.node n)
    apply projection_congr
    rintro ⟨a,b⟩ mem
    have ab := (joins_iff _ a b).mpr (Or.inl mem)
    have ba := (joins_iff _ b a).mpr (Or.inr mem)
    apply Bool.eq_iff_iff.mpr
    simp only [joins_iff,List.mem_filter,touches,removableBonds,ab,ba,and_true]

private theorem consensus_nil {α : Type} [DecidableEq α] (read : Edges → Option α) :
    consensus? [] read = read [] := by
  cases h : read [] with
  | none => simp [consensus?,h]
  | some x =>
    apply (consensus_iff ..).mpr
    intro chosen sub
    simpa [List.sublist_nil.mp sub] using h

private theorem empty_shortcut {α : Type} [DecidableEq α] (es : Edges) (read : Edges → Option α) :
    (if es.isEmpty then read [] else consensus? es read) = consensus? es read := by
  cases es <;> simp [consensus_nil]

/-- Enumerate only removable bonds. The reader may observe the entire projected tree. -/
def projectionConsensus? {α : Type} [DecidableEq α] (core : Edges) (tree : CanonicalSourceTree)
    (read : CanonicalSourceTree → Option α) : Option α :=
  let switches := core.filter (touches (removableBonds core tree))
  let reading := fun chosen => read (project (joins core) (joins chosen) tree)
  if switches.isEmpty then reading [] else consensus? switches reading

theorem projectionConsensus_iff {α : Type} [DecidableEq α] (core : Edges) (tree : CanonicalSourceTree)
    (read : CanonicalSourceTree → Option α) (x : α) :
    projectionConsensus? core tree read = some x ↔ ∀ chosen, chosen.Sublist core →
      read (project (joins core) (joins chosen) tree) = some x := by
  rw [projectionConsensus?,empty_shortcut _ (fun chosen => read (project (joins core) (joins chosen) tree)),consensus_iff]
  constructor
  · intro h chosen sub
    rw [← project_restrict core chosen tree]
    exact h _ (sub.filter _)
  · intro h chosen sub
    exact h _ (sub.trans (List.filter_sublist ..))



theorem projectionConsensus_no_copies {α : Type} [DecidableEq α] (core : Edges) (tree : CanonicalSourceTree)
    (read : CanonicalSourceTree → Option α) (empty : removableBonds core tree = []) :
    projectionConsensus? core tree read = read (project (joins core) (joins []) tree) := by
  have filtered : core.filter (touches []) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e _
    simp [touches,joins]
  rw [projectionConsensus?,empty,filtered]
  rfl

/-- A fixed physical reading, such as helicity from a specified oriented path
and its reference coordinates, agrees under every core-copy policy. -/
theorem fixed_reading {α : Type} [DecidableEq α] (edges : Edges) (result : Option α) :
    consensus? edges (fun _ => result) = result := by
  cases result with
  | none => simp [consensus?]
  | some x => exact (consensus_iff edges _ x).mpr fun _ _ => rfl

/-- For an extended axis, fix the two terminal multiple bonds to one real
edge each and certify the result over every subset of the interior bonds.
The two-edge allene has no interior choice. -/
def terminalConsensus? {α : Type} [DecidableEq α] (axis : Edges) (read : Edges → Option α) : Option α := do
  let first::rest := axis | none
  let last::middle := rest.reverse | none
  consensus? middle.reverse (fun chosen => read (first :: (chosen ++ [last])))

theorem terminalConsensus_iff {α : Type} [DecidableEq α] (first last : Nat × Nat) (inner : Edges)
    (read : Edges → Option α) (x : α) :
    terminalConsensus? (first :: (inner ++ [last])) read = some x ↔
      ∀ sub, sub.Sublist inner → read (first :: (sub ++ [last])) = some x := by
  simpa [terminalConsensus?] using
    consensus_iff inner (fun sub => read (first :: (sub ++ [last]))) x

/-- Preserve the ordinary multiple-bond expansion at every interior edge.
Only the two terminal bonds are selected for traversal as single real edges. -/
def terminalReading? {α : Type} (axis : Edges) (read : Edges → Option α) : Option α := do
  let first :: rest := axis | none
  let last ← rest.getLast?
  read [first,last]

theorem terminalReading_of_consensus {α : Type} [DecidableEq α] (first last : Nat × Nat)
    (inner : Edges) (read : Edges → Option α) (x : α)
    (h : terminalConsensus? (first :: (inner ++ [last])) read = some x) :
    terminalReading? (first :: (inner ++ [last])) read = some x := by
  have atEmpty := (terminalConsensus_iff first last inner read x).mp h [] (List.nil_sublist _)
  simpa [terminalReading?] using atEmpty

/-- Fully written cumulenes with a carbon axis and two exterior rays at each
end. Ranking uses the unmodified complete canonical keys on the exterior. -/
private def supported (m : RawMolecule) (allowCarbenium allowDivalent : Bool) :=
  m.stereochemicalAdmissible? && m.bonds.all (fun b => b.kind == .single || b.kind == .double) &&
    m.atoms.zipIdx.all fun (a,i) =>
      !a.aromatic && a.isotope?.isNone && a.explicitHydrogens == 0 &&
      if a.charge != 0 then
        allowCarbenium && a.charge == 1 && a.element == .C && (m.writtenNeighbors i).length == 3 &&
          (m.writtenNeighbors i).all fun j => m.bondOrder i j == 1 && m.atomZAt j == 6
      else match a.element with
      | .C => m.incidentBondOrderSum i == 4 ||
          (allowDivalent && a.explicitHydrogens? == some 0 && a.tetrahedral?.isNone &&
            (m.writtenNeighbors i).length == 2 &&
            (m.writtenNeighbors i).all fun j => m.bondOrder i j == 1 && m.atomZAt j == 6)
      | .O => m.incidentBondOrderSum i == 2
      | .H | .F | .Cl | .Br | .I => m.incidentBondOrderSum i == 1
      | _ => false

/-- Find the unique supported maximal carbon axis with these physical terminals. -/
private def chainFor? (m : RawMolecule) (i j : Nat) (allowCarbenium allowDivalent : Bool) : Option (List Nat) := do
  guard (supported m allowCarbenium allowDivalent)
  let [chain] := m.extendedDoubleBondChains.filter (fun c =>
    c.head? == some (min i j) && c.getLast? == some (max i j)) | none
  guard (chain.Nodup && chain.all (fun atom => m.atomZAt atom == 6))
  return chain

def chainWith? (m : RawMolecule) (i j : Nat) (allowCarbenium : Bool) :=
  chainFor? m i j allowCarbenium false

/-- Formal, fully written carbon skeleton for auxiliary donor ranking. A neutral
two-coordinate carbon requires a bracket declaration of zero hydrogens and two
single bonds to carbon. The graph specifies connectivity, not a spin state. -/
def auxiliaryChain? (m : RawMolecule) (i j : Nat) := chainFor? m i j true true

/-- Neutral constitutionally ranked axis. -/
def chain? (m : RawMolecule) (i j : Nat) := chainWith? m i j false

/-- All four cross-axis pairs must have signs compatible with one torsion. -/
def axial? (xyz : Nat → Option CartesianPoint3) (p q a b x y : Nat) : Option AxialDescriptor := do
  let pt ← xyz p
  let qt ← xyz q
  let axial := fun u v => do axialDescriptorOfSpatialReferences? pt qt (← xyz u) (← xyz v)
  let hi ← axial a x
  let other ← axial b x
  guard (hi != other && (← axial a y) == other && (← axial b y) == hi)
  return hi

/-- Assign a perceived maximal cumulene by its constitutionally ranked terminal references. -/
def cumuleneFromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    Option StereoOutcome := do
  guard (g.positions.length == m.atomCount)
  let chain ← chain? m i j
  let (p,pIn,q,qIn) ← cumulatedChainTerminalFrame? chain
  let (a,b) ← RingMonoalkeneReport.Exocyclic.strictReferences? m p pIn
  let (x,y) ← RingMonoalkeneReport.Exocyclic.strictReferences? m q qIn
  let xyz := fun v => g.positions[v]?
  if chain.length % 2 == 0 then
    let cis ← RingMonoalkeneReport.Exocyclic.cisArm? xyz p q a b x y
    return .alkene (if cis then .Z else .E)
  return .axial (← axial? xyz p q a b x y)

theorem cumulene_reverse (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    cumuleneFromRaw? m g i j = cumuleneFromRaw? m g j i := by
  simp only [cumuleneFromRaw?,chain?,chainWith?,chainFor?,Nat.min_comm i j,Nat.max_comm i j]

end TetraStereo.Engine.RingCoreCopies
assert_kernel_only TetraStereo.Engine.RingCoreCopies.exterior_preserved
assert_kernel_only TetraStereo.Engine.RingCoreCopies.ring_duplicate_preserved
assert_kernel_only TetraStereo.Engine.RingCoreCopies.exterior_forest
assert_kernel_only TetraStereo.Engine.RingCoreCopies.point_core
assert_kernel_only TetraStereo.Engine.RingCoreCopies.fixed_reading
assert_kernel_only TetraStereo.Engine.RingCoreCopies.consensus_iff
assert_kernel_only TetraStereo.Engine.RingCoreCopies.terminalConsensus_iff
assert_kernel_only TetraStereo.Engine.RingCoreCopies.cumulene_reverse
assert_kernel_only TetraStereo.Engine.RingCoreCopies.terminalReading_of_consensus
assert_kernel_only TetraStereo.Engine.RingCoreCopies.interior_duplicate_preserved
