import PartnerTetherForks

/-! The isolated pi bonds in the haloalkyl family survive as duplicate
occurrences, with the authoritative Rule 1a labels of the represented carbons. -/
namespace PartnerForkLabels
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerDepth.Molecules PartnerRingTopology PartnerHydrogenInventory PartnerDonorBranches PartnerTetherForks
open private source_bounds from PartnerHydrogenChildren
open private written_blocks Block.specs endBlocks from PartnerHydrogenInventory
open private carbon endAtom from PartnerDepth
open private duplicate from PartnerTetherForks
open private realStep from TetraStereo.Engine.RingEndocyclicCoreCut

private theorem segment_facts (n : Nat) (e : RawBond) (mem : e ∈ (segments n).flatMap Segment.bonds) :
    e.kind = .single ∧ (5 ≤ e.source ∨ 5 ≤ e.target) ∧ e.source ≠ e.target := by
  cases e with
  | mk a b k =>
    simp only [segments,List.flatMap_cons,List.flatMap_nil,List.mem_append,in_segment,List.not_mem_nil,
      or_false,Option.some.injEq,reduceCtorEq] at mem
    change k = .single ∧ (5 ≤ a ∨ 5 ≤ b) ∧ a ≠ b
    rcases mem with h|h|h|h|h|h|h|h <;> grind

private theorem good (n : Nat) (once high : Bool) : (skeleton n once high).WellFormed := by
  intro e he
  obtain ⟨a,b⟩ := source_bounds n once high e he
  unfold BondEndpointsOK
  rw [(heavy_counts n once high).1]
  refine ⟨a,b,?_⟩
  rw [heavy_bonds,List.mem_append] at he
  rcases he with core|tail
  · simp at core
    rcases core with rfl|rfl <;> simp
  · exact (segment_facts n e tail).2.2

private theorem nonnegative (n : Nat) (once high : Bool) (a : AtomSpec)
    (mem : a ∈ (skeleton n once high).atoms) : 0 ≤ a.charge := by
  rw [written_blocks] at mem
  obtain ⟨block,hb,ha⟩ := List.mem_flatMap.mp mem
  have eq : a = block.atom := List.eq_of_mem_replicate ha
  rw [eq]
  have allRows : ∀ b ∈ blocks n once high, 0 ≤ b.atom.charge := by
    cases once <;> cases high <;> simp [blocks,endBlocks,carbon,endAtom,AtomSpec.aliphatic]
  exact allRows _ hb

private theorem pi_sites (n : Nat) (once high : Bool) (v : Nat) :
    (skeleton n once high).localizedMancudeVertex v =
      (v==0 || v==1 || (!once && (v==3 || v==4))) := by
  let es := (segments n).flatMap Segment.bonds
  have empty : es.filter (fun e => e.kind.order == 2 && (e.source == v || e.target == v)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [(segment_facts n e he).1,ParsedBondKind.order]
  have vertex : (skeleton n once high).localizedMancudeVertex v =
      ((skeleton n once high).incidentDoubleBondCount v == 1) := by
    unfold localizedMancudeVertex
    cases h : (skeleton n once high).atomAt? v with
    | none => simp
    | some a =>
      have pos := nonnegative n once high a (listGet?_eq_some_implies_mem _ _ _ h)
      simp [show ¬a.charge < 0 by omega]
  rw [vertex]
  dsimp only [es] at empty
  unfold incidentDoubleBondCount
  rw [heavy_bonds,List.filter_append,empty,List.append_nil]
  by_cases small : v ≤ 4
  · interval_cases v <;> cases once <;> decide
  · have miss (a : Nat) (ha : a ≤ 4) : (a == v) = false ∧ (v == a) = false := by
      simp [show a ≠ v by omega,show v ≠ a by omega]
    cases once <;> simp [ParsedBondKind.order,miss 0 (by decide),miss 1 (by decide),
      miss 3 (by decide),miss 4 (by decide)]

private def piEdges (once : Bool) : List (Nat × Nat) :=
  if once then [(0,1)] else [(0,1),(3,4)]

/-- In either written scaffold, the only candidate conjugated edges are
the isolated target double bond and, when present, the remote double bond. -/
theorem candidates (n : Nat) (once high : Bool) :
    (molecularGraph n once high).localizedMancudeCandidateEdges = piEdges once := by
  rw [molecularGraph,withExplicitHydrogens_localizedMancudeCandidateEdges _ (good n once high)]
  let m := skeleton n once high
  let edge := fun b : RawBond =>
    if (b.kind.order == 1 || b.kind.order == 2) && m.localizedMancudeVertex b.source &&
      m.localizedMancudeVertex b.target then some (b.source,b.target) else none
  have empty : ((segments n).flatMap Segment.bonds).filterMap edge = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    have outside (a : Nat) (ha : 5 ≤ a) : m.localizedMancudeVertex a = false := by
      rw [pi_sites]
      simp [show a ≠ 0 by omega,show a ≠ 1 by omega,show a ≠ 3 by omega,show a ≠ 4 by omega]
    obtain ⟨_,l|r,_⟩ := segment_facts _ _ he
    · simp [edge,outside _ l]
    · simp [edge,outside _ r]
  change m.bonds.filterMap edge = _
  rw [heavy_bonds,List.filterMap_append,empty,List.append_nil]
  cases once <;> simp [edge,m,pi_sites,piEdges,ParsedBondKind.order]

theorem no_resonance_edges (n : Nat) (once high : Bool) :
    (molecularGraph n once high).localizedMancudeEdges = [] := by
  unfold localizedMancudeEdges
  rw [candidates]
  cases once <;> decide

/-- Every multiple-bond copy in the family, in any construction history,
receives the unaveraged atomic number of its physical atom. -/
theorem multiple_label (n : Nat) (once high : Bool) (p : CanonicalBranchNode) (d : Nat)
    (copy : p.provenance = .multipleBondDuplicate d) :
    (molecularGraph n once high).canonicalRule1aLabelAuthoritative? p =
      some ⟨(molecularGraph n once high).atomZAt p.atom,1⟩ := by
  simp [canonicalRule1aLabelAuthoritative?,copy,mancudeRule1aLabelAuthoritative?,no_resonance_edges,containsUndirectedEdge]

private theorem core_carbon (n : Nat) (once high : Bool) (a : Nat) (small : a < 5) :
    (molecularGraph n once high).atomZAt a = 6 := by
  let raw := skeleton n once high
  have atCore : ∃ spec, raw.atomAt? a = some spec ∧ spec.element = .C := by
    interval_cases a <;> cases once <;>
      simp [raw,atomAt?,listGet?_eq_getElem?,written_blocks,blocks,Block.specs,List.replicate_succ,carbon,AtomSpec.aliphatic]
  obtain ⟨spec,found,element⟩ := atCore
  have after := raw.withExplicitHydrogens_atomAt?_of_lt _ _ found
  change raw.withExplicitHydrogens.atomZAt a = 6
  simp [atomZAt,after,materializedAtomSpec,element,Element.atomicNumber]

theorem remote_labels (n : Nat) (once high right : Bool) :
    let m := molecularGraph n once high
    let near := nearNode n right
    let far := farNode n right
    m.canonicalRule1aLabelAuthoritative? (duplicate near 4) = some ⟨6,1⟩ ∧
    m.canonicalRule1aLabelAuthoritative? (duplicate far 3) = some ⟨6,1⟩ ∧
    m.canonicalRule1aLabelAuthoritative? (realStep far (haloArm n)) = some ⟨6,1⟩ ∧
    m.canonicalRule1aLabelAuthoritative? (realStep far (ether n)) = some ⟨8,1⟩ := by
  let m := molecularGraph n once high
  have block := (arm_elements n once high).2
  change (List.range' (haloArm n) (2*n+6)).map m.atomZAt = labels n 17 17 at block
  have atC := congrArg (fun xs : List Nat => xs[0]?) block
  have atO := congrArg (fun xs : List Nat => xs[n+2]?) block
  have oxy : m.atomZAt (ether n) = 8 := by
    have b : n+2 < 2*n+6 := by omega
    have s : (List.replicate (n+1) 6).length ≤ n+2 := by simp
    simp only [List.getElem?_map,List.getElem?_range',b,Option.map_some,Nat.one_mul,labels,
      List.getElem?_append_right s,List.length_replicate,show n+2-(n+1)=1 by omega] at atO
    simpa [ether,Nat.add_assoc] using atO
  have carb : m.atomZAt (haloArm n) = 6 := by simpa [labels,List.replicate_succ] using atC
  dsimp only
  constructor
  · rw [multiple_label _ _ _ _ _ rfl]; exact congrArg (fun z => some (⟨z,1⟩ : CIPAtomicLabel)) (core_carbon _ _ _ 4 (by decide))
  constructor
  · rw [multiple_label _ _ _ _ _ rfl]; exact congrArg (fun z => some (⟨z,1⟩ : CIPAtomicLabel)) (core_carbon _ _ _ 3 (by decide))
  · exact ⟨congrArg (fun z => some (⟨z,1⟩ : CIPAtomicLabel)) carb,
      congrArg (fun z => some (⟨z,1⟩ : CIPAtomicLabel)) oxy⟩

open RingAlkeneAuxiliary
open private source children component? remoteDistance comparisonRoot? cut from TetraStereo.Engine.RingAlkeneAuxiliary

private abbrev read (m : RawMolecule) (fuel depth : Nat) (back t : CanonicalSourceTree) :=
  component? m remoteDistance (fun _ _ _ => some none) fuel depth back t none

private theorem first_row (m : RawMolecule) (fuel depth : Nat) (back t : CanonicalSourceTree)
    (z : Nat) (key : CanonicalRule3Key)
    (label : m.canonicalRule1aLabelAuthoritative? (source t) = some ⟨z,1⟩)
    (finished : read m fuel depth back t = some key) :
    ∃ tail, key.constitutional.rule1a = [([],⟨z,1⟩)] :: tail := by
  cases fuel with
  | zero => contradiction
  | succ f =>
    unfold read component? at finished
    obtain ⟨ks,_,rest⟩ := Option.bind_eq_some_iff.mp finished
    obtain ⟨r,root,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    unfold canonicalRootKeyAuthoritativeWithRule1b? at root
    rw [label] at root
    cases h : remoteDistance depth (source t) <;> simp [h] at root
    subst r
    exact ⟨_,rfl⟩

/-- For any successful full reads of the two physical components, the
production comparator places the ether above both the growing carbon and
the retained carbon copy at the far fork. No tail layers are prescribed. -/
theorem far_oxygen_priority (n : Nat) (once high right copied : Bool)
    (ofuel cfuel od cd : Nat) (oback cback ot ct : CanonicalSourceTree) (o c : CanonicalRule3Key)
    (oxygen : source ot = realStep (farNode n right) (ether n))
    (carbon : source ct = if copied then duplicate (farNode n right) 3 else realStep (farNode n right) (haloArm n))
    (ro : read (molecularGraph n once high) ofuel od oback ot = some o)
    (rc : read (molecularGraph n once high) cfuel cd cback ct = some c) :
    compareCanonicalRule3Keys o c = .gt := by
  have labels := remote_labels n once high right
  have lo := first_row _ _ _ _ _ 8 _ (oxygen ▸ labels.2.2.2) ro
  have lab : (molecularGraph n once high).canonicalRule1aLabelAuthoritative? (source ct) = some ⟨6,1⟩ := by
    rw [carbon]; cases copied <;> first | exact labels.2.1 | exact labels.2.2.1
  obtain ⟨otail,ho⟩ := lo
  obtain ⟨ctail,hc⟩ := first_row _ _ _ _ _ 6 _ lab rc
  have greater : compareSparseCanonicalLayers compareRule1aValue
      (mapCanonicalAtomicLayers o.constitutional.rule1a) (mapCanonicalAtomicLayers c.constitutional.rule1a) = .gt := by
    have val : compareRule1aValue (canonicalLabelValue ⟨8,1⟩) (canonicalLabelValue ⟨6,1⟩) = .gt := by
      rw [← compareCIPAtomicLabel_eq_compare_labelValue]; decide
    rw [ho,hc]
    simp [mapCanonicalAtomicLayers,mapCanonicalAtomicLayer,canonicalAtomicEntryValue,compareSparseCanonicalLayers,
      compareSparseCanonicalLayer,compareSparseCanonicalEntry,compareLex,Ordering.byKey,flip,compareCanonicalPath,List.compareLex,val]
  simp [compareCanonicalRule3Keys,canonicalRule3Observable,compareCanonicalRule3Observable,
    compareConstitutionalObservable,Ordering.byKey,compareLex,greater]

private def ranks (m : RawMolecule) (t back : CanonicalSourceTree) : Option (List CanonicalBranchNode) := do
  let keys ← (children t).mapM fun branch =>
    read m (2*m.atomCount+3) 1 (cut t branch (some back)) branch
  let sorted := sortCanonicalRule3Keys keys
  sorted.mapM fun k => do
    let st ← k.constitutional.sourceTree?
    return source st

private def next? (t : CanonicalSourceTree) (a : Nat) : Option CanonicalSourceTree := do
  let [c] := (children t).filter fun c => (source c).atom == a && !(source c).forcedLeaf | none
  return c

private def inspect (m : RawMolecule) (n : Nat) (once right : Bool) (root : CanonicalSourceTree) : Bool := Id.run do
  let mut t := root
  let mut back := none
  for a in itinerary n right do
    let some childTree := next? t a | return false
    back := some (cut t childTree back)
    t := childTree
  let near := nearNode n right
  let far := farNode n right
  if source t != near then return false
  let some nearBack := back | return false
  let some ft := next? t 4 | return false
  if source ft != far then return false
  if !decide (((children t).map source).Perm (forkChildren n once right false)) ||
     !decide (((children ft).map source).Perm (forkChildren n once right true)) then return false
  let some nearOrder := ranks m t nearBack | return false
  let some farOrder := ranks m ft (cut t ft back) | return false
  let expectedNear := [realStep near 4,realStep near (side n)] ++ (if once then [] else [duplicate near 4])
  let expectedFar := [realStep far (ether n),realStep far (haloArm n)] ++ (if once then [] else [duplicate far 3])
  return nearOrder == expectedNear && farOrder == expectedFar

private def replay : IO Unit := do
  for n in [0,1,2,3,5,8] do
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let some whole := comparisonRoot? m 0 | throw (IO.userError "missing authoritative tree")
        for policy in [false,true] do
          let edge := RingCoreCopies.joins [(0,1)]
          let view := RingCoreCopies.project edge (fun a b => policy && edge a b) whole
          for right in [false,true] do
            unless inspect m n once right view do
              throw (IO.userError s!"fork mismatch at n={n}, single={once}, swap={high}, policy={policy}, right={right}")
    IO.println s!"ring={2*n+10}, 16 directed traversals, 32 complete fork orders"

#eval replay

end PartnerForkLabels
assert_kernel_only PartnerForkLabels.candidates
assert_kernel_only PartnerForkLabels.no_resonance_edges
assert_kernel_only PartnerForkLabels.remote_labels
assert_kernel_only PartnerForkLabels.far_oxygen_priority
