import TetraStereo.Engine.RingMonoalkeneReport

/-! Molecular witnesses for the exocyclic ring law. Atom IDs are the zero-based
indices of the authors' VS214 and VS246 V2000 records. Hydrogen parents are
listed in atom order. VS246 also has a written H at index 6. -/
namespace TetraStereo.Examples.ExocyclicRingReports
open OneCenter Engine RingMonoalkeneReport Exocyclic
open LocalizedGenericMarkedRecalculation (Geometry)

private def single (p : Nat × Nat) : RawBond := ⟨p.1,p.2,.single⟩

private def graph (atoms : List Element) (db : Nat × Nat) (edges : List (Nat × Nat))
    (firstH : Nat) (parents : List Nat) : RawMolecule where
  atoms := atoms.map AtomSpec.aliphatic
  bonds := [⟨db.1,db.2,.double⟩] ++ edges.map single ++
    parents.zipIdx.map fun (parent,i) => single (parent,firstH+i)

def vs214 := graph (List.replicate 16 .C ++ List.replicate 28 .H) (0,6)
  [(0,1),(0,2),(1,3),(2,4),(3,5),(4,5),(5,12),(6,7),(6,8),(7,9),(8,10),
    (9,11),(10,11),(11,14),(12,13),(14,15)] 16
  [1,1,2,2,3,3,4,4,5,7,7,8,8,9,9,10,10,11,12,12,13,13,13,14,14,15,15,15]

def vs246 := graph (List.replicate 6 .C ++ [.H] ++ List.replicate 3 .C ++ List.replicate 15 .H)
  (1,2) [(0,1),(2,3),(3,4),(4,5),(5,6),(5,7),(5,8),(8,9),(2,9)] 10
  [0,0,0,1,3,3,4,4,7,7,7,8,8,9,9]

private def left : RingFace := ⟨5,1,2,3,4,12,24,false,false⟩
private def right : RingFace := ⟨11,7,8,9,10,14,33,false,false⟩
private def mono : RingFace := ⟨5,3,9,4,8,7,6,false,false⟩
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem graphs_admitted : supported vs214 = true ∧ supported vs246 = true := by decide +kernel

private def doubleFrame : BondFrame := ⟨0,6,.ring left,.ring right⟩
private def singleFrame : BondFrame := ⟨1,2,.alkyl 0 13,.ring mono⟩

private theorem paired_frame : frame? vs214 = some doubleFrame := rfl
private theorem single_frame : frame? vs246 = some singleFrame := rfl

/-- Every coordinate table gives the same pseudoasymmetric hand at both
VS214 centres if the geometry decides, including the reflected column. -/
theorem paired_report (g : SpatialConfiguration) :
    combined? vs214 g [5,11] = (do
      guard (g.positions.length == 44)
      let geom : Geometry := fun n => g.positions[n]?
      let h ← hand? geom 0 6 left (.ring right)
      let pair := some (LocalizedTetrahedralRSPseudoDescriptor.pseudoasymmetric (pseudoRSOfRS h),
        LocalizedTetrahedralRSPseudoDescriptor.pseudoasymmetric (pseudoRSOfRS h))
      return [(5,pair),(11,pair)]) := by
  change fromRaw? vs214 g [5,11] = _
  simp only [fromRaw?,graphs_admitted.1,Bool.true_and,paired_frame]
  change (guard (g.positions.length == 44) : Option Unit).bind _ = _
  congr 1
  funext _
  let geom : Geometry := fun n => g.positions[n]?
  have same := ring_hands_equal geom 0 6 left right
  simp only [List.mapM_cons,List.mapM_nil,stereoRow?,doubleFrame,left,right]
  simp [Exocyclic.pair?,FarEnd.atomAuxiliary,RingFace.atOppositeCenter,FarEnd.auxiliary,geom,left,right] at same ⊢
  rw [←same]
  cases h : hand? (fun n => g.positions[n]?) 0 6 left (.ring right) <;>
    simp only [left,right] at h <;> rw [h] <;> rfl

/-- Every VS246 coordinate table, including geometries with undefined
side or tetrahedral volume, is determined by the single-ring comparison. -/
theorem single_report (g : SpatialConfiguration) :
    combined? vs246 g [5] = (do
      guard (g.positions.length == 25)
      let h ← hand? (fun n => g.positions[n]?) 2 1 mono (.alkyl 0 13)
      return [(5,some (.chiral h,.chiral h.swap))]) := by
  change fromRaw? vs246 g [5] = _
  simp only [fromRaw?,graphs_admitted.2,Bool.true_and,single_frame]
  change (guard (g.positions.length == 25) : Option Unit).bind _ = _
  congr 1
  funext _
  cases h : hand? (fun n => g.positions[n]?) 2 1 mono (.alkyl 0 13) <;>
    simp [List.mapM_cons,stereoRow?,singleFrame,Exocyclic.pair?,FarEnd.atomAuxiliary,mono] at h ⊢ <;> simp [h]

theorem paired_bond (g : SpatialConfiguration) :
    bond? vs214 g = (do
      guard (g.positions.length == 44)
      let h ← hand? (fun n => g.positions[n]?) 0 6 left (.ring right)
      return .alkene (if h == .R then .Z else .E)) := by
  simp only [bond?,bondAt?,frameOutcome?,graphs_admitted.1,Bool.true_and,paired_frame]
  change (guard (g.positions.length == 44) : Option Unit).bind _ = _
  congr 1
  funext _
  simp only [doubleFrame,Option.bind_eq_bind,
    show (FarEnd.ring left).auxiliary = .ring left from rfl,
    show (FarEnd.ring right).auxiliary = .ring right from rfl,bond_center]
  cases hand? (fun n => g.positions[n]?) 0 6 left (.ring right) with
  | none => rfl
  | some h => cases h <;> rfl

theorem single_bond (g : SpatialConfiguration) :
    bond? vs246 g = (do
      guard (g.positions.length == 25)
      let h ← hand? (fun n => g.positions[n]?) 2 1 mono (.alkyl 0 13)
      return .enantiomorphicDoubleBond (if h == .R then .seqCis else .seqTrans)) := by
  simp only [bond?,bondAt?,frameOutcome?,graphs_admitted.2,Bool.true_and,single_frame]
  change (guard (g.positions.length == 25) : Option Unit).bind _ = _
  congr 1
  funext _
  simp only [singleFrame,Option.bind_eq_bind]
  simp only [show (FarEnd.ring mono).auxiliary = .ring mono from rfl,
    show (FarEnd.alkyl 0 13).auxiliary = .alkyl 0 13 from rfl]
  rw [bond_swap _ 2 1 (.ring mono) (.alkyl 0 13),bond_center]
  cases hand? (fun n => g.positions[n]?) 2 1 mono (.alkyl 0 13) with
  | none => rfl
  | some h => cases h <;> rfl

/-- Two cyclobutanes coupled by C=C. One opposite CH bears methyl, the
other ethyl. This is the smallest mixed-length pair in this family. -/
def methylEthyl := graph (List.replicate 11 .C ++ List.replicate 18 .H) (0,4)
  [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(2,8),(6,9),(9,10)] 11
  [1,1,2,3,3,5,5,6,7,7,8,8,8,9,9,10,10,10]

private def methylFace : RingFace := ⟨2,1,3,1,3,8,13,false,false⟩
private def ethylFace : RingFace := ⟨6,5,7,5,7,9,18,true,false⟩
private def mixedFrame : BondFrame := ⟨0,4,.ring methylFace,.ring ethylFace⟩

private theorem mixed_frame : frame? methylEthyl = some mixedFrame := rfl
private theorem mixed_admitted : supported methylEthyl = true := by decide +kernel

private def descriptorPair (h : RS) : RingNestedActivePair.Labels :=
  (.pseudoasymmetric (pseudoRSOfRS h),.pseudoasymmetric (pseudoRSOfRS h))

/-- The public atom endpoint gives opposite lowercase hands at the two centres
for every deciding coordinate table. Either reflected column gives the same pair. -/
theorem methyl_ethyl_report (g : SpatialConfiguration) :
    combined? methylEthyl g [2,6] = (do
      guard (g.positions.length == 29)
      let h ← hand? (fun n => g.positions[n]?) 0 4 methylFace (FarEnd.ring ethylFace).auxiliary
      return [(2,some (descriptorPair h)),(6,some (descriptorPair h.swap))]) := by
  change fromRaw? methylEthyl g [2,6] = _
  simp only [fromRaw?,mixed_admitted,Bool.true_and,mixed_frame]
  change (guard (g.positions.length == 29) : Option Unit).bind _ = _
  congr 1
  funext _
  let geom : Geometry := fun n => g.positions[n]?
  have eqn := coupled_ring_parity geom 0 4 methylFace ethylFace
  let a := hand? geom 0 4 methylFace (FarEnd.ring ethylFace).auxiliary
  let b := hand? geom 4 0 ethylFace (FarEnd.ring methylFace).auxiliary
  change a.map (· == .R) = b.map (· == .S) at eqn
  let row (n : Nat) (v : Option RS) :=
    (v.bind (fun h => some (descriptorPair h))).bind (fun pair => some (n,some pair))
  have lrow : stereoRow? methylEthyl g (some mixedFrame) 2 = row 2 a := rfl
  have rrow : stereoRow? methylEthyl g (some mixedFrame) 6 = row 6 b := rfl
  simp only [List.mapM_cons,List.mapM_nil,lrow,rrow]
  change _ = (do let x ← a; return [(2,some (descriptorPair x)),(6,some (descriptorPair x.swap))])
  revert eqn
  cases a with
  | none => exact fun _ => rfl
  | some x =>
    cases b with
    | none => intro impossible; cases impossible
    | some y => cases x <;> cases y <;> intro parity <;> first | rfl | cases parity

end TetraStereo.Examples.ExocyclicRingReports
assert_kernel_only TetraStereo.Examples.ExocyclicRingReports.paired_report
assert_kernel_only TetraStereo.Examples.ExocyclicRingReports.single_report
assert_kernel_only TetraStereo.Examples.ExocyclicRingReports.paired_bond
assert_kernel_only TetraStereo.Examples.ExocyclicRingReports.single_bond
assert_kernel_only TetraStereo.Examples.ExocyclicRingReports.methyl_ethyl_report
