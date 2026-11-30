import TetraStereo.Engine.RingMonoalkeneReport

/-! Blue Book P-92.2.2, example 2, figure P92220c. The six carbons use
the published locant minus one. Hydrogens are separate vertices. -/
set_option autoImplicit false
namespace TetraStereo.Examples.BlueBookBicyclohexene
open OneCenter Engine RingMonoalkeneReport
open LocalizedGenericMarkedRecalculation (readback?)

def molecule : RawMolecule where
  atoms := List.replicate 6 (.aliphatic .C) ++ List.replicate 8 (.aliphatic .H)
  bonds := [⟨1,2,.double⟩] ++
    ([(0,1),(2,3),(3,4),(4,0),(0,5),(5,4),
      (0,6),(1,7),(2,8),(3,9),(3,10),(4,11),(5,12),(5,13)] :
      List (Nat × Nat)).map fun (a,b) => ⟨a,b,.single⟩

/-- Drawing-plane carbon positions, positive z toward the viewer. Both hashed
bridgehead C–H bonds point away. The other six H positions do not enter either
volume. These are constructed coordinates, not measured coordinates. -/
def geometry : SpatialConfiguration where
  positions := [⟨0,2,0⟩,⟨-2,1,0⟩,⟨-2,-1,0⟩,⟨0,-2,0⟩,⟨2,-1,0⟩,⟨2,1,0⟩,
    ⟨0,3,-1⟩,⟨-3,2,0⟩,⟨-3,-2,0⟩,⟨0,-3,1⟩,⟨0,-3,-1⟩,⟨3,-2,-1⟩,⟨3,2,1⟩,⟨3,2,-1⟩]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem supported_graph : supported molecule = true := by decide +kernel
theorem c1_order : priority? molecule 0 = some [1,4,5,6] := by decide +kernel
theorem c5_order : priority? molecule 4 = some [0,5,3,11] := by decide +kernel

/-- The two complete atomic-number expansions tie. The represented-atom
distance gives the strict C6 > C4 comparison in the source explanation. -/
theorem c5_deciding_rule :
    (do
      let c6 ← key? molecule 4 5
      let c4 ← key? molecule 4 3
      return (RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel c6.rule1a c4.rule1a,
        RawMolecule.compareSparseCanonicalLayers RawMolecule.compareRule1bRootDistance c6.rule1b c4.rule1b)) =
      some (.eq,.gt) := by decide +kernel

private def labels (h : RS) : Option RingNestedActivePair.Labels := some (.chiral h,.chiral h.swap)

/-- All requests, including noncentres, repeats and invalid IDs. Only the two
ordered bridgehead determinants depend on the supplied coordinates. -/
def expected (g : SpatialConfiguration) (ids : List Nat) : Option RingGroupedReport.Report := do
  guard (g.positions.length == 14)
  ids.mapM fun id => do
    guard (id < 14)
    if id = 0 then return (id,labels (← readback? (fun n => g.positions[n]?) [1,4,5,6]))
    if id = 4 then return (id,labels (← readback? (fun n => g.positions[n]?) [0,5,3,11]))
    return (id,none)

private theorem row_formula (g : SpatialConfiguration) (id : Nat) :
    row? molecule g id = (do
      guard (id < 14)
      if id = 0 then return (id,labels (← readback? (fun n => g.positions[n]?) [1,4,5,6]))
      if id = 4 then return (id,labels (← readback? (fun n => g.positions[n]?) [0,5,3,11]))
      return (id,none)) := by
  by_cases h : id < 14
  · interval_cases id <;> rfl
  · have outside : molecule.atoms[id]? = none := List.getElem?_eq_none (by exact Nat.le_of_not_gt h)
    simp [row?,outside,guard,h]

theorem raw_report (g : SpatialConfiguration) (ids : List Nat) :
    combined? molecule g ids = expected g ids := by
  change fromRaw? molecule g ids = _
  simp only [fromRaw?,supported_graph,Bool.true_and,expected]
  congr 1
  funext _
  have noExo : Exocyclic.frame? molecule = none := rfl
  rw [noExo]
  change ids.mapM (stereoRow? molecule g none) = _
  have ordinary (id : Nat) : stereoRow? molecule g none id = row? molecule g id := by
    by_cases valid : id < 14
    · interval_cases id <;> rfl
    · obtain ⟨k, rfl⟩ : ∃ k, id = k + 14 := ⟨id - 14, by omega⟩
      rfl
  exact congrArg (fun f => ids.mapM f) (funext fun id => (ordinary id).trans (row_formula g id))

theorem published_bridgeheads :
    combined? molecule geometry [0,4] = some [(0,labels .S),(4,labels .R)] := by
  rw [raw_report]
  decide +kernel

theorem reflected_bridgeheads :
    combined? molecule ⟨geometry.positions.map CartesianPoint3.reflectX⟩ [0,4] =
      some [(0,labels .R),(4,labels .S)] := by
  rw [raw_report]
  decide +kernel

end TetraStereo.Examples.BlueBookBicyclohexene
assert_kernel_only TetraStereo.Examples.BlueBookBicyclohexene.c5_deciding_rule
assert_kernel_only TetraStereo.Examples.BlueBookBicyclohexene.raw_report
assert_kernel_only TetraStereo.Examples.BlueBookBicyclohexene.published_bridgeheads
assert_kernel_only TetraStereo.Examples.BlueBookBicyclohexene.reflected_bridgeheads
