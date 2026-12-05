import TetraStereo.Engine.RingClosureFocusInference

namespace Rule1bFocusInference
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open RingClosureOriginBisector RingClosureFocusInference
open private coreTree? source children component? from TetraStereo.Engine.RingAlkeneAuxiliary

private def copyAt? (v : CanonicalSourceTree) (parentPath : List Nat) (atom : Nat)
    (isRing : Bool) : Option CanonicalBranchNode := do
  let c ← RingTwoSidedDonors.follow? parentPath ⟨v,none⟩
  let [n] := ((children c.tree).map source).filter fun n =>
    n.atom == atom && (match n.provenance with
      | .ringDuplicate _ => isRing
      | .multipleBondDuplicate _ => !isRing
      | _ => false) | none
  return n

/-- Bicyclo[3.1.0]hex-2-ene. Carbon indices are the Blue Book locants minus one. -/
private def bicyclo : RawMolecule := {
  atoms := (List.replicate 6 Element.C ++ List.replicate 8 Element.H).map AtomSpec.aliphatic
  bonds := ⟨1,2,.double⟩ :: ([(0,1),(2,3),(3,4),(4,0),(4,5),(5,0),
    (0,6),(1,7),(2,8),(3,9),(3,10),(4,11),(5,12),(5,13)] : List (Nat × Nat)).map
    fun (a,b) => ⟨a,b,.single⟩ }

private def sourceCut? : Option Cut := do
  let v ← coreTree? bicyclo 4 []
  let a ← copyAt? v [5,0] 4 true
  let b ← copyAt? v [3,2] 1 false
  pairCut? v a b

/-- The two duplicates depicted in the Blue Book, located on the molecular
digraph, impose exactly this restriction on an arbitrary focus address. -/
theorem source_pair_focus (f : Address) :
    sourceCut?.map (·.wins f) = some (decide (¬ [4,3,2] <+: f)) := by
  have data : sourceCut?.map (fun c => (c.boundary,c.insideWins)) =
      some (some [4,3,2],false) := by decide
  cases h : sourceCut? with
  | none => simp [h] at data
  | some c =>
    cases c with
    | mk p flag =>
      simp [h] at data
      obtain ⟨rfl,rfl⟩ := data
      simp [Cut.wins]

private def realPaths : Nat → CanonicalSourceTree → List Address
  | 0,_ => []
  | n+1,t =>
    let row := source t
    (if row.provenance == .realAtom then [row.history.reverse] else []) ++ (children t).flatMap (realPaths n)

private def armAt? (m : RawMolecule) (v : CanonicalSourceTree) (path : Address)
    (ligand : Nat) : Option CanonicalBranchKey := do
  let [arm] := (children v).filter (fun t => (source t).atom == ligand) | none
  let dist := RingAuxiliaryClosureChoice.distance? .auxiliary v path.reverse
  let key ← component? m dist (fun _ _ _ => some none) (2*m.atomCount+3) 1 v arm none
  return key.constitutional

private def fullAt? (v : CanonicalSourceTree) (f : Address) : Option Ordering := do
  compareCanonicalBranchKeys? (← armAt? bicyclo v f 5) (← armAt? bicyclo v f 3)

private def predicted (f : Address) : Ordering := if [4,3,2] <+: f then .lt else .gt

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
/-- Exhaust the real occurrences of this molecular digraph. The full C-6/C-4
constitutional comparison changes at precisely the depicted pair's boundary. -/
theorem source_full_focus {v : CanonicalSourceTree} (tree : coreTree? bicyclo 4 [] = some v)
    {f : Address} (real : f ∈ realPaths (bicyclo.atomCount+3) v) :
    fullAt? v f = some (predicted f) := by
  have census : (coreTree? bicyclo 4 []).any (fun t => (realPaths (bicyclo.atomCount+3) t).all
      fun p => fullAt? t p == some (predicted p)) = true := by decide +kernel
  rw [tree] at census
  simp only [Option.any_some,List.all_eq_true,beq_iff_eq] at census
  exact census f real

private def blueBook : IO Unit := do
  let m := bicyclo
  let some v := coreTree? m 4 [] | throw (IO.userError "bicyclo digraph")
  let some right := copyAt? v [5,0] 4 true | throw (IO.userError "ring duplicate (5)")
  let some left := copyAt? v [3,2] 1 false | throw (IO.userError "multiple-bond duplicate (2)")
  let some a := represented? v right | throw (IO.userError "real C-5")
  let some b := represented? v left | throw (IO.userError "real C-2")
  let some obs := pairCut? v right left | throw (IO.userError "source pair")
  unless a.history.reverse == [4] && b.history.reverse == [4,3,2,1] &&
      obs.boundary == some [4,3,2] && !obs.insideWins && obs.wins [4] && obs.wins [4,3] &&
      !(obs.wins [4,3,2]) do throw (IO.userError s!"Blue Book focus boundary {repr obs}")
  let some keys := RingAuxiliaryClosureChoice.keysAt? m 4 [] .construction v ⟨v,none⟩ |
    throw (IO.userError "root ligand keys")
  let some x := keys.lookup 5 | throw (IO.userError "C-6 ray")
  let some y := keys.lookup 3 | throw (IO.userError "C-4 ray")
  let oneA := compareSparseCanonicalLayers compareCIPAtomicLabel x.rule1a y.rule1a
  let total := compareCanonicalBranchKeys x y
  let oneB := compareSparseCanonicalLayers compareRule1bRootDistance x.rule1b y.rule1b
  let some c1 := keys.lookup 0 | throw (IO.userError "C-1 ray")
  let some h := keys.lookup 11 | throw (IO.userError "H ray")
  unless oneA == .eq && oneB == .gt && total == .gt && compareCanonicalBranchKeys? c1 x == some .gt &&
      compareCanonicalBranchKeys? y h == some .gt do throw (IO.userError "published ligand ranking")
  let fs := realPaths (m.atomCount+3) v
  let mut mismatches := []
  let mut wins := 0
  let mut ties := 0
  for f in fs do
    let some full := fullAt? v f | throw (IO.userError "incomplete comparison")
    if full == .gt then wins := wins+1
    if full == .eq then ties := ties+1
    if full != (if obs.wins f then .gt else .lt) then mismatches := f :: mismatches
  unless fs.length == 38 && wins == 29 && ties == 0 && mismatches.isEmpty do
    throw (IO.userError s!"full ligand comparison diverged at {mismatches}")
  IO.println s!"Every real focus on the C-5 digraph: {fs.length} total, {wins} favor C-6, {ties} ties, {mismatches.length} differ from the duplicate-pair prediction. Disagreeing addresses (zero-based): {mismatches}."
  IO.println s!"Blue Book P-92.2.2 example 2: ring (5) and bond (2) resolve to [5] and [5,4,3,2]. Published priority holds outside [5,4,3]; native C-6/C-4 Rule 1a={repr oneA}, full={repr total}."

private def spiro (m : RawMolecule) : IO Unit := do
  let some v := coreTree? m 0 [] | throw (IO.userError "spiro tree")
  let localCut (x y z w : Nat) : Option Cut := do
    let shallow ← copyAt? v [x,y,z] 0 true
    let deep ← copyAt? v [x,y,w] x true
    pairCut? v deep shallow
  let some l := localCut 1 3 2 4 | throw (IO.userError "first spiro cut")
  let some r := localCut 5 7 6 8 | throw (IO.userError "second spiro cut")
  unless l.boundary == some [0,1] && r.boundary == some [0,5] &&
      l.wins [0,1,3] && r.wins [0,5,7] do throw (IO.userError "spiro cuts")
  for (a,b) in [(false,false),(true,false),(false,true),(true,true)] do
    let result := diagnose [⟨some [0],true⟩,observed l a,observed r b]
    match result with
    | .inl (x,y) =>
      unless a && b && x.boundary != y.boundary do throw (IO.userError "unexpected conflict")
      IO.println "spiro: both auxiliary preferences together have no common focus."
    | .inr p =>
      unless !(a && b) && l.wins p == a && r.wins p == b do throw (IO.userError "invalid focus")
      IO.println s!"spiro: left={a}, right={b}, shortest address {p}."

#eval show IO Unit from do
  blueBook
  let data ← IO.FS.readFile "validation/ring-chronology/OriginMetricSpiro.mol"
  let lines := data.splitOn "\n"
  let cells := fun (s : String) => (s.splitOn " ").filter (!·.isEmpty)
  let some atoms := ((lines.drop 4).take 13).mapM (fun row => do
    let e ← (cells row)[3]?
    let z ← ([("C",Element.C),("O",.O),("H",.H)]).lookup e
    return AtomSpec.aliphatic z) | throw (IO.userError "spiro atoms")
  let some bonds := ((lines.drop 17).take 16).mapM (fun row => do
    let a :: b :: "1" :: _ := cells row | none
    return (⟨(← a.toNat?)-1,(← b.toNat?)-1,.single⟩ : RawBond)) | throw (IO.userError "spiro bonds")
  spiro {atoms,bonds}

end Rule1bFocusInference
assert_kernel_only Rule1bFocusInference.source_pair_focus
assert_kernel_only Rule1bFocusInference.source_full_focus
