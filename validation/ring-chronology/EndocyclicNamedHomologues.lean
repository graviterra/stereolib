import EndocyclicFreshFace

/-! Specialize the graph theorem to heptyl, octyl, and decyl cyclooctene.
Replay the finite admission and frame checks independently of coordinates. -/
namespace EndocyclicNamedHomologues
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RawRingClosure
open EndocyclicDoubleReturn OccurrenceNuclearKey
open LocalizedGenericMarkedRecalculation (Geometry)

private instance (m : RawMolecule) : DecidableRel (Linked m) := fun a b =>
  decidable_of_iff (m.bonds.any (fun e => e.connects a b) = true) (by simp [Linked])

def length (j : Fin 3) := if j.val = 0 then 7 else if j.val = 1 then 8 else 10

def skeleton (j : Fin 3) : RawMolecule :=
  let l := length j
  { atoms := List.replicate (8+l) (.aliphatic .C)
    bonds := (List.range 7).map (fun i => ⟨i,i+1,.single⟩) ++ [⟨7,0,.double⟩,⟨0,8,.single⟩] ++
      (List.range' 8 (l-1)).map (fun i => ⟨i,i+1,.single⟩) }

private def ring (j : Fin 3) : Ring (skeleton j) 0 where
  first := 1
  rest := [2,3,4,5,6]
  partner := 7
  simple := by decide
  edges := by fin_cases j <;> decide
  doubleEdge := by fin_cases j <;> decide
  rootCarbon := by fin_cases j <;> decide
  carbons := by fin_cases j <;> decide
  internal := by fin_cases j <;> decide
  partnerValence := by fin_cases j <;> decide

private def chain (j : Fin 3) : AlkylGraphPath.Arm (skeleton j) 0 where
  spacers := List.range' 8 (length j-1)
  tip := 8+length j-1
  simple := by fin_cases j <;> decide
  edges := by fin_cases j <;> decide
  carbon := by fin_cases j <;> decide
  internal := by fin_cases j <;> decide
  terminal := by fin_cases j <;> decide

def mol (j : Fin 3) := (skeleton j).withExplicitHydrogens

private def checks (j : Fin 3) : Bool :=
  let m := mol j
  admissible? (skeleton j) && admissible? m && decide (m.localizedMancudeEdges = []) &&
    (List.range m.atomCount).all (fun i => decide (m.incidentBondOrderSum i ≤ authoritativeChildSlots)) &&
    RingAlkeneConfiguration.supported m &&
    decide ((RingAlkeneConfiguration.frame? m 0 7).map Subtype.val = some (EndocyclicFreshFace.frame (ring j) (chain j)))

theorem all_geometries (j : Fin 3) (ok : checks j = true) (g : SpatialConfiguration)
    (size : g.positions.length = (mol j).atomCount) :
    RingAlkeneConfiguration.endpointRootedBond? (mol j) g 0 7 =
      (RingMonoalkeneReport.Exocyclic.cisArm? (fun i => g.positions[i]?) 0 7 1 8 6 (EndocyclicFreshFace.partnerH (ring j))).map
        (fun cis => if cis then .Z else .E) := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨raw,adm⟩,isolated⟩,width⟩,supported⟩,found⟩ := ok
  have dom : Ordinary (mol j) := ⟨(admissible?_eq_true_iff _).mp adm,isolated,width⟩
  have ad := (admissible?_eq_true_iff _).mp raw
  have actual := EndocyclicFreshFace.geometry ad dom (ring j) (chain j) (Nat.zero_le _) supported found g size
  have attach : (chain j).spacers.headD (chain j).tip = 8 := by fin_cases j <;> decide
  simpa only [EndocyclicFreshFace.frame,RingAlkeneConfiguration.Frame.cis?,attach] using actual

#eval show IO Unit from do
  for j in List.finRange 3 do
    unless checks j do throw (IO.userError s!"alkyl length {length j} failed graph or frame checks")
    IO.println s!"alkyl length {length j}: graph and frame accepted"

end EndocyclicNamedHomologues
assert_kernel_only EndocyclicNamedHomologues.all_geometries
