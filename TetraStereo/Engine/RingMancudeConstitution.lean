import TetraStereo.Engine.RingMancudePositions
import TetraStereo.Engine.RingAlkeneRefinement




namespace TetraStereo.Engine.RingMancudeConstitution
open OneCenter RawMolecule

abbrev Edges := List (Nat × Nat)

/-- Change only Kekulé bond orders in the specified ring edges. -/
def redraw (es : Edges) (chosen : Nat → Nat → Bool) (m : RawMolecule) : RawMolecule :=
  {m with bonds := m.bonds.map fun b => if containsUndirectedEdge es b.source b.target then
    {b with kind := if chosen b.source b.target then .double else .single} else b}

private def skeleton (es : Edges) := redraw es (fun _ _ => false)

theorem erase_redraw (es chosen m) : skeleton es (redraw es chosen m) = skeleton es m := by
  unfold skeleton redraw
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply]
  split <;> simp_all

/-- The construction only uses the matched component topology and the
σ skeleton, including unchanged multiple bonds outside the components. -/
structure Basis where
  graph : RawMolecule
  copies : List (Nat × CIPAtomicLabel)

def basis (es : Edges) (m : RawMolecule) : Basis :=
  let g := skeleton es m
  let copies := (List.range g.atomCount).filterMap fun v => Id.run do
    unless es.any (fun e => e.1 == v || e.2 == v) do return none
    let vs := (edgeComponent es (es.length+1) [v] [v]).eraseDups
    let partners := RingMancudePositions.positions (containsUndirectedEdge es) v (vs.erase v)
    return some (v,⟨(partners.map g.atomZAt).sum, partners.length⟩)
  ⟨g,copies⟩

theorem basis_redraw (es chosen m) : basis es (redraw es chosen m) = basis es m := by
  simp only [basis,erase_redraw]

/-- Explicit input is checked on the physical molecule before erasing π
orders. Vacancies require a different copy construction. -/
def admitted (es : Edges) (m : RawMolecule) : Bool :=
  m.stereochemicalAdmissible? &&
    m.atoms.zipIdx.all (fun (a,i) => !a.aromatic && a.explicitHydrogens == 0 &&
      m.implicitHydrogensAt? i == some 0 && (m.atomMassAt? i).isSome) &&
    m.bonds.all (fun b => b.kind == .single || b.kind == .double || b.kind == .triple) &&
    (List.range m.atomCount).all fun v =>
      !(es.any fun e => e.1 == v || e.2 == v) ||
      ((m.writtenNeighbors v).countP fun w => containsUndirectedEdge es v w && m.bondOrder v w == 2) == 1

def prepare? (m : RawMolecule) : Option Basis :=
  let es := m.localizedMancudeEdges
  if admitted es m then some (basis es m) else none

/-- Preserving the number of incident double bonds preserves the localized
vertices. On a single/double redrawing the entire candidate edge list, and
therefore the bridge-deleted ring graph, stays fixed. -/
theorem detect_redraw (es chosen m)
    (counts : ∀ v, (redraw es chosen m).incidentDoubleBondCount v = m.incidentDoubleBondCount v)
    (eligible : ∀ b ∈ m.bonds, containsUndirectedEdge es b.source b.target = true →
      (b.kind.order == 1 || b.kind.order == 2) = true) :
    (redraw es chosen m).localizedMancudeEdges = m.localizedMancudeEdges := by
  have vertex (v) : (redraw es chosen m).localizedMancudeVertex v = m.localizedMancudeVertex v := by
    simp only [localizedMancudeVertex,counts]
    rfl
  suffices h : (redraw es chosen m).localizedMancudeCandidateEdges = m.localizedMancudeCandidateEdges by
    simp only [localizedMancudeEdges,h]
  unfold localizedMancudeCandidateEdges
  simp only [vertex]
  change (m.bonds.map _).filterMap _ = _
  rw [List.filterMap_map]
  apply List.filterMap_congr
  intro b mem
  cases active : containsUndirectedEdge es b.source b.target with
  | false => simp [Function.comp_apply,active]
  | true =>
    have e := eligible b mem active
    cases bk : b.kind <;> cases ch : chosen b.source b.target <;> simp_all [Function.comp_apply,ParsedBondKind.order]

/-- All downstream observations agree after any redrawing that the intake
accepts with the same component edges. No relation on ligand keys is assumed. -/
theorem prepare_redraw {es m chosen} (detected : m.localizedMancudeEdges = es)
    (again : (redraw es chosen m).localizedMancudeEdges = es)
    (ok : admitted es m = true) (valid : admitted es (redraw es chosen m) = true) :
    prepare? (redraw es chosen m) = prepare? m := by
  simp [prepare?,detected,again,ok,valid,basis_redraw]

structure Observation where
  atomic : ℚ
  distance : Nat
  mass : Nat
  deriving DecidableEq, Repr

abbrev Key := List (List (List Nat × Observation))

def field (f : Observation → α) (k : Key) := k.map (List.map fun (a,v) => (a,f v))

def compareKeys (a b : Key) : Ordering :=
  (compareSparseCanonicalLayers compare (field Observation.atomic a) (field Observation.atomic b)).then
    ((compareSparseCanonicalLayers compareRule1bRootDistance (field Observation.distance a)
      (field Observation.distance b)).then
      (compareSparseCanonicalLayers compare (field Observation.mass a) (field Observation.mass b)))

private def singleton (o : Observation) : Key := [[([],o)]]

private def assemble (o : Observation) (children : List Key) : Key :=
  let ks := children.insertionSort fun a b => (compareKeys a b).isGE = true
  let h := ks.foldl (fun high k => max high k.length) 0
  [([],o)] :: (List.range h).map fun i =>
    ks.zipIdx.flatMap fun (k,j) => (k[i]?.getD []).map fun (a,v) => (j::a,v)

/-- Localized multiple-bond copies use attachment distance. Ring-closure
copies retain the distance to the previously visited atom; only real nodes
carry isotope mass. -/
private def read (g : RawMolecule) (n : CanonicalBranchNode) : Observation :=
  ⟨(match n.provenance with | .phantom _ => 0 | _ => (g.atomZAt n.atom : ℚ)),
    n.rule1bRootDistance, if n.forcedLeaf then 0 else g.atomMassAt n.atom⟩

private def build (x : Basis) : Nat → CanonicalBranchNode → Option Key
  | fuel,n => do
    let o := read x.graph n
    if n.forcedLeaf then return singleton o
    let children := x.graph.canonicalChildren n
    let π := x.copies.lookup n.atom
    if children.isEmpty && π.isNone then return singleton o
    let k+1 := fuel | none
    guard (children.length + π.toList.length ≤ authoritativeChildSlots)
    let keys ← children.mapM (build x k)
    let extra ← π.toList.mapM fun z => do
      guard (z.denominator > 0)
      return singleton ⟨canonicalLabelValue z,n.depth,0⟩
    return assemble o (keys ++ extra)

def Basis.arm? (x : Basis) (history : List Nat) (a : Nat) : Option Key := do
  let n ← RingChemicalPriority.occurrence? x.graph (history ++ [a])
  build x (x.graph.atomCount+1) n

def Basis.rank? (x : Basis) (history : List Nat) (a b : Nat) : Option Ordering := do
  return compareKeys (← x.arm? history a) (← x.arm? history b)

def rank? (m : RawMolecule) (history : List Nat) (a b : Nat) : Option Ordering := do
  (← prepare? m).rank? history a b

/-- Physical E/Z on a fully written C=C outside the delocalized components,
with the digraph independently rooted at each terminus. -/
def Basis.alkene? (x : Basis) (g : SpatialConfiguration) (i j : Nat) : Option AlkeneEZ := do
  let m := x.graph
  let p := min i j
  let q := max i j
  guard (g.positions.length == m.atomCount && m.bondOrder p q == 2 &&
    [p,q].all (fun u => (m.atomAt? u).any (fun a => a.element == .C && a.charge == 0)))
  let [a,b] := (m.writtenNeighbors p).erase q | none
  let [c,d] := (m.writtenNeighbors q).erase p | none
  guard ([a,b].all (fun u => m.bondOrder p u == 1) && [c,d].all (fun u => m.bondOrder q u == 1))
  let cis ← RingMonoalkeneReport.Exocyclic.cisArm? (fun k => g.positions[k]?) p q a b c d
  RingAlkeneRefinement.label cis (← x.rank? [p] a b) (← x.rank? [q] c d)

def alkene? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option AlkeneEZ := do
  (← prepare? m).alkene? g i j

/-- A fully written neutral tetrahedral carbon with four constitutionally
distinct single-bond ligands. Ties leave later stereochemical rules open. -/
def Basis.tetrahedral? (x : Basis) (g : SpatialConfiguration) (v : Nat) : Option RS := do
  let m := x.graph
  let a ← m.atomAt? v
  let ns := m.writtenNeighbors v
  guard (g.positions.length == m.atomCount && a.element == .C && a.charge == 0 &&
    ns.length == 4 && ns.all (fun i => m.bondOrder v i == 1) && (x.copies.lookup v).isNone)
  let ks ← ns.mapM fun i => do return (i, ← x.arm? [v] i)
  let ranked := ks.insertionSort fun a b => (compareKeys a.2 b.2).isGE = true
  guard ((ranked.zip ranked.tail).all fun (a,b) => compareKeys a.2 b.2 == .gt)
  RingDonorGeometry.stableHand? m (fun i => g.positions[i]?) 0 (ranked.map Prod.fst)

def tetrahedral? (m : RawMolecule) (g : SpatialConfiguration) (v : Nat) : Option RS := do
  (← prepare? m).tetrahedral? g v

/-- From raw bond edits alone, every observation on the prepared basis is
independent of the matching. This includes full keys, ligand comparisons,
and both the successful and unassigned alkene outcomes. -/
theorem matching_invariant {m : RawMolecule} (chosen : Nat → Nat → Bool)
    (counts : ∀ v, (redraw m.localizedMancudeEdges chosen m).incidentDoubleBondCount v =
      m.incidentDoubleBondCount v)
    (eligible : ∀ b ∈ m.bonds, containsUndirectedEdge m.localizedMancudeEdges b.source b.target = true →
      (b.kind.order == 1 || b.kind.order == 2) = true)
    (ok : admitted m.localizedMancudeEdges m = true)
    (valid : admitted m.localizedMancudeEdges (redraw m.localizedMancudeEdges chosen m) = true)
    (observe : Basis → Option α) :
    (prepare? (redraw m.localizedMancudeEdges chosen m)).bind observe = (prepare? m).bind observe := by
  rw [prepare_redraw rfl (detect_redraw _ _ _ counts eligible) ok valid]

end TetraStereo.Engine.RingMancudeConstitution
assert_kernel_only TetraStereo.Engine.RingMancudeConstitution.prepare_redraw
assert_kernel_only TetraStereo.Engine.RingMancudeConstitution.matching_invariant

namespace TetraStereo.Engine
/-- Constitutional ranking on perfectly matched mancude rings using attachment distances. -/
abbrev ringMancudeConstitutionalRank? := RingMancudeConstitution.rank?
/-- Independent-root E/Z from a measured external C=C frame, through isotope priority. -/
abbrev ringMancudeConstitutionalAlkene? := RingMancudeConstitution.alkene?
/-- Strict constitutional R/S on a measured neutral tetrahedral carbon. -/
abbrev ringMancudeConstitutionalTetrahedral? := RingMancudeConstitution.tetrahedral?
end TetraStereo.Engine
