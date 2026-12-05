import CyclicOximePendantOccurrences
import CyclicOximeCycloalkylGeometry

namespace CyclicOximePendantPublic
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine
open LocalizedGenericMarkedRecalculation (Geometry mirror)
open private molecule from CycloalkylRelativeControl
open private oximeGeometry from CyclicOximePendantOccurrences
open private coords from CyclicOximePair
open private rotate from CyclicOximeCouplingReplay
open private secondRing from CyclicOximeRawAuxiliaryReplay
open private methylAt from CyclicOximeCycloalkylGeometry

open RingAlkeneAuxiliary
open private compile? requiredRows? from TetraStereo.Engine.RingCyclicOxime
open private coreTree? saturatedTreesIn? from TetraStereo.Engine.RingAlkeneAuxiliary
open private faceSkeleton? trace? from TetraStereo.Engine.RingMonoalkeneReport

private theorem compile_table {m i n f} (hit : compile? m i n = some f) (extra : f.requiredRows ≠ []) :
    ∃ face k path stop, faceSkeleton? m i n = some (face,k) ∧
      RingOximeDonorTable.requiredRows? m i n face = some f.requiredRows ∧
      trace? m m.atomCount i face.nearA = some (path,stop) ∧
      invariantDonorOrder? m i (path ++ [face.center]) [(i,n)] = some f.orders.firstAux ∧
      f.first = face.nearA ∧ f.second = face.nearB := by
  unfold compile? at hit
  iterate 3 obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨face,k⟩,sk,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rows,admit,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨path,stop⟩,seen,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨_,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  iterate 3 obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨main,ord,hit⟩ := Option.bind_eq_some_iff.mp hit
  iterate 3 obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  have ne : rows ≠ [] := extra
  unfold requiredRows? at admit
  split at admit
  · exact (ne (Option.some.inj admit).symm).elim
  · exact ⟨_,_,_,_,sk,admit,seen,ord,rfl,rfl⟩

/-- For a public frame admitted by the new table, the raw tree result
reproduces the reported bond from the measured OH face on that geometry. -/
theorem public_tree {m i n f cfg report} (compiled : compile? m i n = some f)
    (newFrame : f.requiredRows ≠ []) (read : f.read? m cfg = some report) :
    ∃ tree pair h cis, coreTree? m i [(i,n)] = some tree ∧
      (∀ chosen, chosen.Sublist [(i,n)] → saturatedTreesIn? m i f.first f.second
        (RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins chosen) tree) = some pair) ∧
      RingAlkeneDonors.compareTrees? (m.atomCount+2) pair.left pair.right (fun j => cfg.positions[j]?) =
        some ⟨some .fixedPair,if h == RS.R then 2 else -2⟩ ∧
      CyclicOximeCorrelation.face? f cfg = some cis ∧
      report.bond = (if (h == .R) == cis then .seqCis else .seqTrans) := by
  obtain ⟨face,_,_,_,_,admit,seen,ord,first,second⟩ := compile_table compiled newFrame
  obtain ⟨tree,pair,_,_,main,root,views,found,rank,comparison⟩ := RingOximeDonorTable.requiredRows_sound admit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans found))
  cases Option.some.inj (rank.symm.trans ord)
  unfold RingCyclicOxime.Frame.read? at read
  obtain ⟨_,ready,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨x,hx,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨y,hy,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨cis,measured,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨bond,atom⟩,assignment,out⟩ := Option.bind_eq_some_iff.mp read
  cases out
  obtain ⟨h,h1,assignment⟩ := Option.bind_eq_some_iff.mp assignment
  obtain ⟨h',_,assignment⟩ := Option.bind_eq_some_iff.mp assignment
  obtain ⟨z,bondRead,assignment⟩ := Option.bind_eq_some_iff.mp assignment
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp assignment
  cases out
  obtain ⟨_,_,final⟩ := Option.bind_eq_some_iff.mp bondRead
  cases final
  have hands := (RingDonorGeometry.stableHand_iff.mp h1).2.1
  simp [guard] at ready
  refine ⟨tree,pair,h,cis,root,first ▸ second ▸ views,comparison _ _ hands (fun r hr => Option.isSome_iff_ne_none.mpr (ready.2 r hr)),?_,rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,hx,Option.bind_eq_some_iff.mpr ⟨_,hy,measured⟩⟩

/-- Move only H15 so that the main donor lies at the centroid of its four
ligands. The previous fixture put the center on the edge opposite two faces. -/
private def coordinates (face oxygen reflect : Bool) : SpatialConfiguration :=
  let base : Geometry := fun i => if i == 15 then some ⟨3,0,4⟩ else oximeGeometry face oxygen i
  let g := if reflect then mirror base else base
  ⟨(List.range molecule.atomCount).map fun i => (g i).getD ⟨0,0,0⟩⟩

private def checkSaved : IO Unit := do
  for cut in [0,7,19] do
    let m := rotate molecule cut
    let move := fun i => (i+m.atomCount-cut)%m.atomCount
    for face in [false,true] do
      for oxygen in [false,true] do
        for reflect in [false,true] do
          let g := (coordinates face oxygen reflect).positions
          let cfg := SpatialConfiguration.mk (g.drop cut ++ g.take cut)
          -- In the original fixture arm 1 has the S donor hand. Inverting all
          -- coordinates reverses this hand. The near-arm oxygen gives seqCis
          -- exactly when the high arm is arm 1.
          let cis := oxygen == reflect
          let want : RingCyclicOxime.Report := ⟨move 2,if cis then .seqCis else .seqTrans,if cis then .R else .S⟩
          for (p,n) in [(move 0,move 4),(move 4,move 0)] do
            let actual := ringCyclicOximeReport? m cfg p n
            unless actual == some want do throw (IO.userError s!"public report cut={cut} face={face} oxygen={oxygen} reflection={reflect}: {repr actual}, expected {repr want}")
  IO.println "Saved oxime: 48 joint atom/bond reports matched both pendant faces, both OH sides, reflection, three numberings and both endpoint orders."

private def controls : IO Unit := do
  let g := (coordinates true true false).positions
  let some methyl := g[12]? | throw (IO.userError "missing methyl")
  let some donor := g[2]? | throw (IO.userError "missing donor")
  for flat in [g.set 24 methyl,g.set 19 donor,g.set 5 ⟨10,0,0⟩,g.dropLast] do
    unless (ringCyclicOximeReport? molecule ⟨flat⟩ 0 4).isNone do throw (IO.userError "invalid geometry received a public report")

  let raw := (List.range molecule.atomCount).map fun i => (oximeGeometry true true i).getD ⟨0,0,0⟩
  unless (ringCyclicOximeReport? molecule ⟨raw⟩ 0 4).isNone do throw (IO.userError "unstable main donor was assigned")
  let some root := coreTree? molecule 0 [(0,4)] | throw (IO.userError "missing imine tree")
  let some pair := RingCoreCopies.projectionConsensus? [(0,4)] root (saturatedTreesIn? molecule 0 1 3) |
    throw (IO.userError "missing full tree pair")
  let others := [molecule.writtenNeighbors 6,molecule.writtenNeighbors 9]
  let depth := molecule.atomCount+2
  unless RingOximeDonorTable.agrees depth pair [6,1,3,15] others &&
      !(RingOximeDonorTable.agrees depth pair [6,3,1,15] others) &&
      !(RingOximeDonorTable.agrees depth pair [6,1,3,15] (others.take 1)) do
    throw (IO.userError "wrong reference hand or missing distal frame escaped the table")

private def family (r t size : Nat) : IO Unit := do
  let entry := r+2+t
  let far := entry+size/2
  let raw := methylAt (secondRing r t size) far
  let methyl := raw.atomCount-1
  let m := raw.withExplicitHydrogens
  let correlated := decide (t < r/2-1)
  let want : RingCyclicOxime.Coupling := ⟨correlated,correlated⟩
  unless ringCyclicOximeCoupling? m 0 r == some want do throw (IO.userError s!"raw family failed: {r}/{t}/{size}")
  let hyd := fun v => (m.writtenNeighbors v).filter (fun a => m.atomZAt a == 1)
  let [eh] := hyd entry | throw (IO.userError "missing attachment H")
  let [fh] := hyd far | throw (IO.userError "missing distal H")
  for face in [false,true] do
    for oxygen in [false,true] do
      let some cfg := coords m r oxygen true false | throw (IO.userError "missing coordinates")
      let z : ℚ := if face then 1 else -1
      let positions := cfg.positions
        |>.set (entry+1) ⟨20,1,0⟩ |>.set (entry+size-1) ⟨20,-1,0⟩
        |>.set (far-1) ⟨22,1,0⟩ |>.set (far+1) ⟨22,-1,0⟩
        |>.set eh ⟨20,0,2⟩ |>.set methyl ⟨24,0,z⟩ |>.set fh ⟨24,0,-z⟩
      let cis := oxygen == correlated
      let expected : RingCyclicOxime.Report := ⟨r/2,if cis then .seqCis else .seqTrans,if oxygen then .R else .S⟩
      unless ringCyclicOximeReport? m ⟨positions⟩ 0 r == some expected do
        throw (IO.userError s!"joint family report failed: {r}/{t}/{size} face={face} oxygen={oxygen}")

#eval show IO Unit from do
  checkSaved
  controls
  for (r,t,k) in [(4,0,4),(6,1,6),(6,2,8),(8,1,8)] do family r t k
  IO.println "Four further ring/tether combinations gave 16 predicted joint reports across both pendant and OH faces. Flat pendant frames, unstable main donor, collinear OH and truncated coordinates were refused. A reversed reference row and a missing distal frame failed the hand table."

end CyclicOximePendantPublic
assert_kernel_only CyclicOximePendantPublic.public_tree
