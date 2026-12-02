import TetraStereo.Engine.RingAlkeneAuxiliary

/-! A cyclohexane bearing an ethylidene at C1 and a hepta-2,5-dien-4-ylidene
at C4. The latter has two constitutionally identical propenyl references.
All four inputs are unranked physical side pairings. -/
namespace NestedAlkeneAuxiliary
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary

/-- Any classifier whose only geometric input is a list of physical alkene
pairings must give the same result on reflection. This includes arbitrarily
deep nesting, ambiguous frames and any choice of the downstream algorithm. -/
theorem pairings_cannot_distinguish_mirrors {α : Type}
    (fs : List RingAlkeneAuxiliary.Frame) (g : LocalizedGenericMarkedRecalculation.Geometry)
    (classify : Readings → α) :
    classify (fs.map fun f => (f,f.measure (LocalizedGenericMarkedRecalculation.mirror g))) =
      classify (fs.map fun f => (f,f.measure g)) := by
  simp only [RingAlkeneAuxiliary.Frame.measure,RingMonoalkeneReport.Exocyclic.cis_mirror]

private def skeleton : RawMolecule where
  atoms := List.replicate 15 (.aliphatic .C)
  bonds := ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(6,7),(8,9),(10,11),(8,12),(13,14)] :
    List (Nat × Nat)).map (fun (p,q) => ⟨p,q,.single⟩) ++
    ([(0,6),(3,8),(9,10),(12,13)] : List (Nat × Nat)).map (fun (p,q) => ⟨p,q,.double⟩)

def mol := skeleton.withExplicitHydrogens
private def A : RingAlkeneAuxiliary.Frame := ⟨0,6,1,5,7,23⟩
private def B : RingAlkeneAuxiliary.Frame := ⟨3,8,2,4,9,12⟩
private def X : RingAlkeneAuxiliary.Frame := ⟨9,10,8,27,11,28⟩
private def Y : RingAlkeneAuxiliary.Frame := ⟨12,13,8,32,14,33⟩
private def bits (a b : Bool) (x y : Option Bool) : Readings :=
  [(A,some a),(B,some b),(X,x),(Y,y)]

private def outcome (r : Option Report) := r.map fun v =>
  (v.ez,v.left.senior,v.left.rule3Sphere)
private def expected (a b x y : Bool) : Option (AlkeneEZ × Nat × Option Nat) :=
  if x == y then none else
    let first := b == x
    some (if a == first then .Z else .E,if first then 1 else 5,some 4)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- With the two exocyclic frames fixed, changing which propenyl is cis
switches the ethylidene assignment. Equal propenyls leave it unresolved. -/
theorem reference_switch (x y : Bool) :
    outcome (fromReadings? mol (bits true true (some x) (some y)) 0 6) =
      expected true true x y := by
  cases x <;> cases y <;> decide +kernel

/-- Applies to every coordinate table realizing the four measured pairings
on this graph. No ranked reference, auxiliary label, or final E/Z is an input. -/
theorem switch_from_coordinates (g : SpatialConfiguration) (size : g.positions.length = mol.atomCount)
    (x y : Bool) (ha : A.measure (fun v => g.positions[v]?) = some true)
    (hb : B.measure (fun v => g.positions[v]?) = some true)
    (hx : X.measure (fun v => g.positions[v]?) = some x)
    (hy : Y.measure (fun v => g.positions[v]?) = some y) :
    outcome (fromRaw? mol g 0 6) = expected true true x y := by
  have fs : frames mol = [A,B,X,Y] := by decide +kernel
  simpa [fromRaw?,size,fs,ha,hb,hx,hy,bits] using reference_switch x y

open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.cut
  RingAlkeneAuxiliary.forwardTree RingAlkeneAuxiliary.reference? from TetraStereo.Engine.RingAlkeneAuxiliary

private def closureGraph : RawMolecule := RawMolecule.withExplicitHydrogens {
  atoms := List.replicate 12 (.aliphatic .C)
  bonds := [⟨0,1,.double⟩,⟨1,11,.single⟩,⟨0,2,.single⟩,⟨2,3,.single⟩,⟨3,4,.single⟩,
            ⟨4,5,.single⟩,⟨5,6,.double⟩,⟨6,7,.single⟩,⟨7,8,.single⟩,⟨8,0,.single⟩,
            ⟨6,9,.single⟩,⟨9,10,.single⟩,⟨10,2,.single⟩]}

private def follow : List Nat → Option RawMolecule.CanonicalSourceTree → RawMolecule.CanonicalSourceTree →
    Option (RawMolecule.CanonicalSourceTree × RawMolecule.CanonicalSourceTree)
  | [],back,t => return (← back,t)
  | a::rest,back,t => do
    let [child] := (RingAlkeneAuxiliary.children t).filter (fun c =>
      let n := RingAlkeneAuxiliary.source c
      n.atom == a && !n.forcedLeaf) | none
    follow rest (some (RingAlkeneAuxiliary.cut t child back)) child

/-- The two CH₂–CH₂ arms at C6 terminate in earlier real occurrences of
C0 and C2. The complete Rule 1a layers tie. The reference routine must decide
with every subordinate geometry reader disabled. -/
private def closureDecision := do
  let m := closureGraph
  let k ← m.buildCanonicalBranchKeyAuthoritativeWithRule1b
    Rule1bRepresentedProfileFidelity.representedRule1bObservation (m.atomCount+2) (canonicalCenterRoot 0)
  guard k.complete
  let (near,far) ← follow [2,3,4,5,6] none (← k.sourceTree?)
  let arms := RingAlkeneAuxiliary.children far
  let some a := arms.find? (fun t => (RingAlkeneAuxiliary.source t).atom == 7) | none
  let some b := arms.find? (fun t => (RingAlkeneAuxiliary.source t).atom == 9) | none
  let layers := RingAlkeneLocality.atomicLayers m (2*m.atomCount+3)
  let cmp := RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
    (layers (RingAlkeneAuxiliary.forwardTree a)) (layers (RingAlkeneAuxiliary.forwardTree b))
  let copy := fun t v w => do
    let u ← (RingAlkeneAuxiliary.children t).find? (fun t => (RingAlkeneAuxiliary.source t).atom == v)
    let c ← (RingAlkeneAuxiliary.children u).find? (fun t => (RingAlkeneAuxiliary.source t).atom == w)
    guard ((RingAlkeneAuxiliary.source c).forcedLeaf)
    Rule1bRepresentedProfileFidelity.representedRule1bObservation (RingAlkeneAuxiliary.source c)
  return (cmp,← copy a 8 0,← copy b 10 2,← RingAlkeneAuxiliary.reference? m (fun _ _ _ => none) far near)

theorem earlier_duplicate_selects_reference :
    closureDecision = some (.eq,0,1,(7,9)) := by decide +kernel

private structure Sample where
  name : String
  seed : Nat
  points : List (List Int)
  deriving Lean.FromJson

private structure Panel where
  samples : List Sample
  deriving Lean.FromJson

private def label (r : Option Report) := r.map Report.ez

private def coordinates (points : List (List Int)) : SpatialConfiguration :=
  ⟨points.map fun p => ⟨((p[0]! : Int) : ℚ),((p[1]! : Int) : ℚ),((p[2]! : Int) : ℚ)⟩⟩

private def checkCoordinates : IO Unit := do
  let data := include_str "random-rings/alkene-auxiliaries/nested.json"
  let panel ← IO.ofExcept (Lean.Json.parse data >>= Lean.fromJson? (α := Panel))
  let mut outcomes := []
  for sample in panel.samples do
    let g := coordinates sample.points
    let .some [a,b,x,y] := (frames mol).mapM (fun f => f.measure (fun i => g.positions[i]?)) |
      throw (IO.userError s!"ambiguous geometric input {sample.name}")
    let answer := (expected a b x y).map Prod.fst
    unless a && b && outcome (fromRaw? mol g 0 6) == expected a b x y &&
      label (fromRaw? mol g 3 8) == answer &&
      label (fromRaw? mol g 9 10) == some (if x then .Z else .E) &&
      label (fromRaw? mol g 12 13) == some (if y then .Z else .E) do
      throw (IO.userError s!"coordinate disagreement {sample.name}")
    outcomes := (x,y)::outcomes
  unless outcomes.eraseDups.length == 4 && outcomes.length == 4 do
    throw (IO.userError "expected all four terminal configurations")

/-- Two paths with six internal carbons connect bridgeheads 0 and 2.
The closing path 0=1–2 puts the target in two nine-membered rings. Each
long path carries an alkene with two propenyl references. -/
private def bridge (k : Nat) :=
  let path := 0 :: List.range' k 6 ++ [2]
  (path.zip path.tail).map fun (a,b) => RawBond.mk a b .single

private def fork (ring v : Nat) : List RawBond :=
  [⟨ring,v,.double⟩,⟨v,v+1,.single⟩,⟨v+1,v+2,.double⟩,⟨v+2,v+3,.single⟩,
   ⟨v,v+4,.single⟩,⟨v+4,v+5,.double⟩,⟨v+5,v+6,.single⟩]

private def bridged : RawMolecule := RawMolecule.withExplicitHydrogens {
  atoms := List.replicate 29 (.aliphatic .C)
  bonds := [⟨0,1,.double⟩,⟨1,2,.single⟩] ++ bridge 3 ++ bridge 9 ++ fork 5 15 ++ fork 11 22}

private def tiedReadings : Readings :=
  (frames bridged).zip ([true,true,false,true,false,true,false].map some)

private def sharedFrame : SharedHandFrame :=
  ⟨⟨0,1,3,9,2,29⟩,2,7,[1,8,14,30],[1,14,8,30]⟩

open private RingAlkeneAuxiliary.comparisonRoot? RingAlkeneAuxiliary.armEvidence?
  RingAlkeneAuxiliary.constitution? RingAlkeneAuxiliary.tetraOrder? RingAlkeneAuxiliary.planEnd?
  RingAlkeneAuxiliary.EndPlan RingAlkeneAuxiliary.EndPlan.shared RingAlkeneAuxiliary.EndPlan.ranked
  RingAlkeneAuxiliary.exterior? RingAlkeneAuxiliary.orderSides
  RingAlkeneAuxiliary.lookup RingAlkeneAuxiliary.Frame.expand from TetraStereo.Engine.RingAlkeneAuxiliary

private def tiedReader := RingAlkeneAuxiliary.lookup
  (tiedReadings.flatMap fun (f,v) => RingAlkeneAuxiliary.Frame.expand f v)

/-- Quote a candidate tree to share between kernel reductions. The next
equality checks all 257 nodes, including their histories and provenance. -/
elab "bridgeOccurrenceTree%" : term => do
  let some tree := RingAlkeneAuxiliary.comparisonRoot? bridged 0 | throwError "incomplete tree"
  match Lean.Parser.runParserCategory (← Lean.getEnv) `term (reprStr tree) with
  | .error msg => throwError "{msg}"
  | .ok term => Lean.Elab.Term.elabTerm term none

private def bridgeTree : RawMolecule.CanonicalSourceTree := bridgeOccurrenceTree%

private theorem tree_checked : RingAlkeneAuxiliary.comparisonRoot? bridged 0 = some bridgeTree := by
  decide +kernel

private def donor3 : RawMolecule.CanonicalBranchNode :=
  ⟨2,8,[2,8,7,6,5,4,3,0],.realAtom⟩
private def donor9 : RawMolecule.CanonicalBranchNode :=
  ⟨2,14,[2,14,13,12,11,10,9,0],.realAtom⟩

/-- Six ordinary alkene observations in each arm. The singleton donor
occurs at address [0,0,1,0,0,0] in both sorted branches. -/
private def armProfile : List (List RawMolecule.CanonicalNatEntry) :=
  [[],[],[],[([0,0,0],2)],[],[([0,0,0,0,0],2),([0,0,0,1,0],1)],
   [],[],[],[],[],[([0,0,1,0,0,0,1,0,0,0,0],1)],[],
   [([0,0,1,0,0,0,1,0,0,0,0,0,0],2),([0,0,1,0,0,0,1,0,0,0,0,1,0],1)],[],[]]

private theorem arm3_checked : RingAlkeneAuxiliary.armEvidence? bridged tiedReader 0 3 bridgeTree =
    some (armProfile,[([0,0,1,0,0,0],donor3)]) := by decide +kernel

private theorem arm9_checked : RingAlkeneAuxiliary.armEvidence? bridged tiedReader 0 9 bridgeTree =
    some (armProfile,[([0,0,1,0,0,0],donor9)]) := by decide +kernel

private theorem order3_checked : RingAlkeneAuxiliary.tetraOrder? bridged bridgeTree donor3 =
    some [1,8,14,30] := by decide +kernel

private theorem order9_checked : RingAlkeneAuxiliary.tetraOrder? bridged bridgeTree donor9 =
    some [1,14,8,30] := by decide +kernel

open private RingAlkeneAuxiliary.planWithCore? from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem combine_equal_arms (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool)
    (p q a b : Nat) (root : RawMolecule.CanonicalSourceTree)
    (profile : List (List RawMolecule.CanonicalNatEntry)) (addr : List Nat)
    (u v : RawMolecule.CanonicalBranchNode) (orderU orderV : List Nat)
    (rays : RingAlkeneAuxiliary.exterior? m p q = some (a,b))
    (tie : RingAlkeneAuxiliary.constitution? m p a b = some .eq)
    (tree : RingAlkeneAuxiliary.comparisonRoot? m p = some root)
    (x : RingAlkeneAuxiliary.armEvidence? m read p a root = some (profile,[(addr,u)]))
    (y : RingAlkeneAuxiliary.armEvidence? m read p b root = some (profile,[(addr,v)]))
    (atom : u.atom = v.atom) (depth : u.depth = v.depth)
    (ox : RingAlkeneAuxiliary.tetraOrder? m root u = some orderU)
    (oy : RingAlkeneAuxiliary.tetraOrder? m root v = some orderV) :
    RingAlkeneAuxiliary.planEnd? m read p q =
      some (RingAlkeneAuxiliary.EndPlan.shared a b u.atom u.depth orderU orderV) := by
  unfold RingAlkeneAuxiliary.armEvidence? at x y
  unfold RingAlkeneAuxiliary.tetraOrder? at ox oy
  simp [RingAlkeneAuxiliary.planEnd?,RingAlkeneAuxiliary.planWithCore?,rays,tie,RingAlkeneAuxiliary.orderSides,tree,x,y,atom,depth,ox,oy]

private theorem bridgeEnd_checked : RingAlkeneAuxiliary.planEnd? bridged tiedReader 0 1 =
    some (RingAlkeneAuxiliary.EndPlan.shared 3 9 2 7 [1,8,14,30] [1,14,8,30]) :=
  combine_equal_arms bridged tiedReader 0 1 3 9 bridgeTree armProfile [0,0,1,0,0,0]
    donor3 donor9 [1,8,14,30] [1,14,8,30] (by decide +kernel) (by decide +kernel)
    tree_checked arm3_checked arm9_checked rfl rfl order3_checked order9_checked

private theorem oppositeEnd_checked : RingAlkeneAuxiliary.planEnd? bridged tiedReader 1 0 =
    some (RingAlkeneAuxiliary.EndPlan.ranked 2 29) := by decide +kernel

private theorem join_shared_end (m : RawMolecule) (bits : Readings) (p q : Nat) (pq : p ≤ q)
    (a b x y donor sphere : Nat) (u v : List Nat)
    (ok : (RingAlkeneConfiguration.supported m && m.atoms.all (fun atom => atom.element == .C || atom.element == .H) &&
      m.bondOrder p q == 2 && bits.map Prod.fst == frames m) = true)
    (left : RingAlkeneAuxiliary.planEnd? m (RingAlkeneAuxiliary.lookup
      (bits.flatMap fun (f,z) => RingAlkeneAuxiliary.Frame.expand f z)) p q =
      some (RingAlkeneAuxiliary.EndPlan.shared a b donor sphere u v))
    (right : RingAlkeneAuxiliary.planEnd? m (RingAlkeneAuxiliary.lookup
      (bits.flatMap fun (f,z) => RingAlkeneAuxiliary.Frame.expand f z)) q p =
      some (RingAlkeneAuxiliary.EndPlan.ranked x y)) :
    bondPlan? m bits p q = some (.shared ⟨⟨p,q,a,b,x,y⟩,donor,sphere,u,v⟩) := by
  simp only [bondPlan?,Nat.min_eq_left pq,Nat.max_eq_right pq,ok,guard_true,left,right]
  rfl

private theorem expandedNeighbors : bridged.writtenNeighborExact? = true :=
  bridged.writtenNeighborExact?_eq_true_iff.mpr (RawMolecule.withExplicitHydrogens_writtenNeighborExact _)
private theorem edgesOK : bridged.admissible? = true := by decide +kernel
private theorem acceptedBridge : (RingAlkeneConfiguration.supported bridged &&
    bridged.atoms.all (fun a => a.element == .C || a.element == .H) &&
    bridged.bondOrder 0 1 == 2 && tiedReadings.map Prod.fst == frames bridged) = true := by
  unfold RingAlkeneConfiguration.supported RawMolecule.stereochemicalAdmissible?
  rw [edgesOK,expandedNeighbors]
  decide +kernel

/-- From the molecular graph and seven unranked pairings alone, the strict
lower rules select both orders at the one shared carbon in sphere VII. -/
theorem bridge_occurrence_orders : bondPlan? bridged tiedReadings 0 1 = some (.shared sharedFrame) := by
  exact join_shared_end bridged tiedReadings 0 1 (by decide) 3 9 2 29 2 7
    [1,8,14,30] [1,14,8,30] acceptedBridge bridgeEnd_checked oppositeEnd_checked

/-- Every realization of the tied pairings is decided by one tetrahedral
hand and the measured alkene pairing. A flat tetrahedron propagates refusal. -/
theorem bridge_all_coordinates (g : SpatialConfiguration) (size : g.positions.length = bridged.atomCount)
    (pairings : (frames bridged).map (fun f => (f,f.measure (fun i => g.positions[i]?))) = tiedReadings) :
    stereoFromRaw? bridged g 0 1 = (do
      let h ← LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [1,8,14,30]
      let cis ← sharedFrame.rays.measure (fun i => g.positions[i]?)
      return StereoOutcome.enantiomorphicDoubleBond (if (h == RS.R) == cis then .seqCis else .seqTrans)) := by
  simp only [stereoFromRaw?,size,beq_self_eq_true,guard_true,pairings,bridge_occurrence_orders,
    Option.bind_some,Option.bind_eq_bind,BondPlan.outcome?,SharedHandFrame.outcome?]
  change (do
    let x ← LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [1,8,14,30]
    let y ← LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [1,14,8,30]
    guard (x != y)
    let cis ← sharedFrame.rays.measure (fun i => g.positions[i]?)
    return StereoOutcome.enantiomorphicDoubleBond (if (x == RS.R) == cis then .seqCis else .seqTrans)) = _
  rw [LocalizedMarkedTerminalGaugeSwap.readback_swap23 (fun i => g.positions[i]?) 1 8 14 30]
  cases LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [1,8,14,30] with
  | none => rfl
  | some h => cases h <;> rfl

open private RingAlkeneAuxiliary.incidentAt? RingAlkeneAuxiliary.donorRoot RingAlkeneAuxiliary.source
  RingAlkeneAuxiliary.forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary

private def methyleneComparison? (atNode : RawMolecule.CanonicalBranchNode) := do
  let sides ← RingAlkeneAuxiliary.incidentAt? atNode.history.reverse.tail none (RingAlkeneAuxiliary.donorRoot bridged bridgeTree)
  let view := fun atom => do
    let [t] := sides.filter (fun s => (RingAlkeneAuxiliary.source s).atom == atom) | none
    return RingAlkeneLocality.atomicLayers bridged (2*bridged.atomCount+3) (RingAlkeneAuxiliary.forwardTree t)
  let x ← view 8
  let y ← view 14
  let cmp := RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
  return (cmp (x.take 7) (y.take 7),cmp (x.take 8) (y.take 8))

/-- The two methylenes at the donor have identical atomic profiles for
seven spheres. Sphere VIII favors the incoming arm in each occurrence. -/
theorem bridge_first_difference :
    methyleneComparison? donor3 = some (.eq,.gt) ∧
    methyleneComparison? donor9 = some (.eq,.lt) := by decide +kernel

elab "bridgePoints%" seed:num : term => do
  let data := include_str "random-rings/alkene-auxiliaries/nested-bridge.json"
  let parsed ← Lean.ofExcept (Lean.Json.parse data >>= Lean.fromJson? (α := Panel))
  let [sample] := parsed.samples.filter (fun s => s.seed == seed.getNat) |
    throwError "expected exactly one coordinate table for seed {seed.getNat}"
  unless sample.points.length == 71 && sample.points.all (fun p => p.length == 3) do
    throwError "incomplete C₂₉H₄₂ coordinate table"
  return Lean.toExpr sample.points

private def tiedSample := coordinates (bridgePoints% 73199)
private def tiedMirror : SpatialConfiguration := ⟨tiedSample.positions.map CartesianPoint3.reflectX⟩

/-- End-to-end on the frozen integer-coordinate structure and its reflection. -/
theorem saved_bridge_pair :
    stereoFromRaw? bridged tiedSample 0 1 = some (.enantiomorphicDoubleBond .seqCis) ∧
    stereoFromRaw? bridged tiedMirror 0 1 = some (.enantiomorphicDoubleBond .seqTrans) := by
  constructor
  · exact (bridge_all_coordinates tiedSample (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  · exact (bridge_all_coordinates tiedMirror (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)

/-- Encode a physical pairing using the actual written order of a presentation. -/
private def pair? (f : RingAlkeneAuxiliary.Frame) (p q a x : Nat) (cis : Bool) : Option Bool := do
  if p == f.p && q == f.q then return cis == ((a == f.a) == (x == f.x))
  if p == f.q && q == f.p then return cis == ((a == f.x) == (x == f.a))
  none

private def checkBridge (m : RawMolecule) (idx : Nat → Nat) (c x y : Bool) : Bool := Id.run do
  let specs := [(0,1,3,2,c),(5,15,4,16,true),(16,17,15,18,x),(19,20,15,21,!x),
                (11,22,10,23,true),(23,24,22,25,y),(26,27,22,28,!y)]
  let readings := (frames m).map fun f => (f,specs.findSome? fun (p,q,a,z,v) =>
    pair? f (idx p) (idx q) (idx a) (idx z) v)
  let answer := fromReadings? m readings (idx 0) (idx 1)
  if x == y then return answer.isNone
  let some r := answer | return false
  let rank := if idx 0 < idx 1 then r.left else r.right
  return rank.rule3Sphere == some 4 && rank.senior == idx (if x then 3 else 9) &&
    r.ez == (if c == x then .Z else .E)

/-- Independent physical frames always name a carbon reference first. This
also tracks which of the two real bridge paths is senior at atom zero. -/
private def checkBridgeCoordinates : IO Unit := do
  let data := include_str "random-rings/alkene-auxiliaries/nested-bridge.json"
  let panel ← IO.ofExcept (Lean.Json.parse data >>= Lean.fromJson? (α := Panel))
  let axes : List RingAlkeneAuxiliary.Frame := [
    ⟨0,1,3,9,2,29⟩,⟨5,15,4,6,16,19⟩,⟨16,17,15,51,18,52⟩,⟨19,20,15,56,21,57⟩,
    ⟨11,22,10,12,23,26⟩,⟨23,24,22,61,25,62⟩,⟨26,27,22,66,28,67⟩]
  let ez := fun v : Bool => if v then AlkeneEZ.Z else .E
  let mut targets := []
  for sample in panel.samples do
    let g := coordinates sample.points
    let some [c,a,x,xx,b,y,yy] := axes.mapM (fun f => f.measure (fun i => g.positions[i]?)) |
      throw (IO.userError s!"ambiguous endocyclic sample {sample.name}")
    let l := a == x
    let r := b == y
    let target := if l == r then none else some (ez (c == l))
    let expectedBonds := [target,some (ez l),some (ez x),some (ez xx),some (ez r),some (ez y),some (ez yy)]
    let mirrored : SpatialConfiguration := ⟨g.positions.map CartesianPoint3.reflectX⟩
    let reports := axes.map fun f => fromRaw? bridged g f.p f.q
    let mirrorReports := axes.map fun f => fromRaw? bridged mirrored f.p f.q
    unless x != xx && y != yy && reports == mirrorReports && reports.map label == expectedBonds &&
      (reports.head?.join.map fun v => (v.left.senior,v.left.rule3Sphere)) ==
        target.map (fun _ => (if l then 3 else 9,some 4)) do
      throw (IO.userError s!"endocyclic coordinate disagreement {sample.name}")
    let seq := fun together => StereoOutcome.enantiomorphicDoubleBond
      (if together then .seqCis else .seqTrans)
    let ordinary := fun (z : AlkeneEZ) => StereoOutcome.alkene (if z == .Z then .Z else .E)
    let expectedStereo := expectedBonds.map (·.map ordinary)
    let original := axes.map fun f => stereoFromRaw? bridged g f.p f.q
    let reflection := axes.map fun f => stereoFromRaw? bridged mirrored f.q f.p
    let ordered := if target.isNone then expectedStereo.set 0 (some (seq true)) else expectedStereo
    let reflected := if target.isNone then expectedStereo.set 0 (some (seq false)) else expectedStereo
    unless original == ordered && reflection == reflected do
      throw (IO.userError s!"shared-donor descriptor {sample.name}")
    let rev := fun i => bridged.atomCount-1-i
    let reversed : RawMolecule := {
      atoms := bridged.atoms.reverse
      bonds := bridged.bonds.reverse.map fun e => ⟨rev e.target,rev e.source,e.kind⟩}
    unless stereoFromRaw? reversed ⟨g.positions.reverse⟩ (rev 0) (rev 1) == original.head?.join &&
      stereoFromRaw? reversed ⟨mirrored.positions.reverse⟩ (rev 1) (rev 0) == reflection.head?.join do
      throw (IO.userError s!"renumbered bridgehead {sample.name}")
    if target.isNone then
      -- Flatten the donor by putting H30 on the position of its first ligand.
      -- None of the seven measured alkene frames contains H30.
      let some first := g.positions[1]? | throw (IO.userError "missing atom 1")
      let flat : SpatialConfiguration := ⟨g.positions.set 30 first⟩
      unless axes.map (fun f => f.measure (fun i => flat.positions[i]?)) ==
        axes.map (fun f => f.measure (fun i => g.positions[i]?)) &&
        (stereoFromRaw? bridged flat 0 1).isNone do
        throw (IO.userError "flat shared donor")
    targets := target::targets
  unless targets.eraseDups.length == 3 && targets.length == 3 do
    throw (IO.userError "expected E, Z and a tie at the shared ring alkene")

/-- Each fork has opposite propenyls. Vary which is Z independently on
each fork, both fork pairings and the central pairing. -/
private def checkPlans : IO Unit := do
  let bs := [false,true]
  for c in bs do
    for a in bs do
      for x in bs do
        for b in bs do
          for y in bs do
            let specs := [(0,1,3,2,c),(5,15,4,16,a),(16,17,15,18,x),(19,20,15,21,!x),
              (11,22,10,23,b),(23,24,22,25,y),(26,27,22,28,!y)]
            let readings := (frames bridged).map fun f => (f,specs.findSome? fun (p,q,u,v,t) =>
              pair? f p q u v t)
            let left := a == x
            let expected := if left == (b == y) then BondPlan.shared sharedFrame else
              .ordinary (if c == left then .Z else .E)
            unless bondPlan? bridged readings 0 1 == some expected do
              throw (IO.userError s!"unexpected ranked frame {c}/{a}/{x}/{b}/{y}")

/-- Removing the pendants and varying both equal bridges moves the only
donor to sphere k+1. Its incoming arm still ranks second at either occurrence. -/
private def checkBridgeLengths : IO Unit := do
  for k in [5,6,7,8] do
    let path := fun start =>
      let atoms := 0 :: List.range' start k ++ [2]
      (atoms.zip atoms.tail).map (fun (a,b) => RawBond.mk a b .single)
    let m : RawMolecule := RawMolecule.withExplicitHydrogens {
      atoms := List.replicate (2*k+3) (.aliphatic .C)
      bonds := [⟨0,1,.double⟩,⟨1,2,.single⟩] ++ path 3 ++ path (k+3)}
    let [h] := (m.writtenNeighbors 2).filter (fun v => m.atomZAt v == 1) |
      throw (IO.userError "missing donor hydrogen")
    let [f] := frames m | throw (IO.userError "expected one alkene")
    for bit in [false,true] do
      let some (.shared hand) := bondPlan? m [(f,some bit)] 0 1 |
        throw (IO.userError s!"missing hand at bridge length {k}")
      unless hand.donor == 2 && hand.sphere == k+1 && hand.rays.a == 3 &&
        hand.firstOrder == [1,k+2,2*k+2,h] && hand.secondOrder == [1,2*k+2,k+2,h] do
        throw (IO.userError s!"incorrect ligand order at bridge length {k}")

def replay : IO Unit := do
  checkCoordinates
  checkBridgeCoordinates
  checkPlans
  checkBridgeLengths
  let rev := fun i => bridged.atomCount-1-i
  let reversed : RawMolecule := {
    atoms := bridged.atoms.reverse
    bonds := bridged.bonds.reverse.map fun e => ⟨rev e.target,rev e.source,e.kind⟩}
  for a in [false,true] do
    for b in [false,true] do
      for x in [false,true] do
        for y in [false,true] do
          unless outcome (fromReadings? mol (bits a b (some x) (some y)) 0 6) ==
            expected a b x y do throw (IO.userError "ethylidene truth table")
          unless (fromReadings? mol (bits a b none (some y)) 0 6).isNone &&
            (fromReadings? mol (bits a b (some x) none) 0 6).isNone do
            throw (IO.userError "assigned without required geometry")
  for c in [false,true] do
    for x in [false,true] do
      for y in [false,true] do
        unless checkBridge bridged id c x y && checkBridge reversed rev c x y do
          throw (IO.userError s!"endocyclic nested references {c}/{x}/{y}")
  IO.println "7 Cartesian tables and 3 reflections (58 bond queries), 16 exocyclic assignments or ties, 32 missing readings, 16 endocyclic readings, 32 ordinary/Rule 5 plans, 8 homologous bridge plans"

end NestedAlkeneAuxiliary
assert_kernel_only NestedAlkeneAuxiliary.earlier_duplicate_selects_reference
assert_kernel_only NestedAlkeneAuxiliary.pairings_cannot_distinguish_mirrors
assert_kernel_only NestedAlkeneAuxiliary.reference_switch
assert_kernel_only NestedAlkeneAuxiliary.switch_from_coordinates

assert_kernel_only NestedAlkeneAuxiliary.bridge_occurrence_orders
assert_kernel_only NestedAlkeneAuxiliary.bridge_all_coordinates
assert_kernel_only NestedAlkeneAuxiliary.bridge_first_difference
assert_kernel_only NestedAlkeneAuxiliary.saved_bridge_pair

def main := NestedAlkeneAuxiliary.replay
