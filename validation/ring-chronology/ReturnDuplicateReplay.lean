import ReturnDuplicateArm

namespace ReturnDuplicateReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open Rule1bRepresentedProfileFidelity ReturnDuplicatePriority

/-- A Kekulé pyridine, benzene, or a cycloalkene bearing a straight alkyl
arm on atom zero. Preserve all atom IDs on hydrogen expansion. -/
private def specimen (size arm : Nat) (alternating : Bool) (nitrogen : Option Nat)
    (isotope reverse : Bool) : RawMolecule := Id.run do
  let atoms := (List.range (size+arm)).map fun i =>
    if some i == nitrogen then AtomSpec.aliphatic .N
    else if i == 0 && isotope then {element := .C, isotope? := some 13}
    else .aliphatic .C
  let cycle := (List.range size).map fun i =>
    (⟨i,(i+1)%size,if i == 0 || (alternating && i%2 == 0) then .double else .single⟩ : RawBond)
  let chain := (List.range arm).map fun i =>
    (⟨if i == 0 then 0 else size+i-1,size+i,.single⟩ : RawBond)
  let bonds := cycle ++ chain
  let m : RawMolecule := {atoms,bonds := if reverse then bonds.reverse.map (fun b => ⟨b.target,b.source,b.kind⟩) else bonds}
  return m.withExplicitHydrogens

private def check (m : RawMolecule) (path : List Nat) (start : Nat)
    (expected : ℚ) (rep attached : Ordering) : IO Unit := do
  unless m.stereochemicalAdmissible? do throw (IO.userError "invalid chemical graph")
  let some n := RingChemicalPriority.occurrence? m path | throw (IO.userError "missing ring walk")
  let kids := m.canonicalChildren n
  let x := piCopy n start
  let y := closure n start
  unless x != y && kids.contains x && kids.contains y && m.canonicalTerminal x &&
      m.canonicalTerminal y do throw (IO.userError "missing distinct terminal siblings")
  unless (m.canonicalRule1aLabelAuthoritative? x).map canonicalLabelValue == some expected do
    throw (IO.userError s!"wrong multiple-bond label after {path}")
  for f in [0,m.atomCount+1] do
    unless order? m representedRule1bObservation f n start == some rep &&
      order? m rule1bRootDistanceObservation f n start == some attached do
      throw (IO.userError s!"wrong complete-key order after {path}")

  let root :: ligand :: tail := path | throw (IO.userError "missing ligand")
  let some entry := RingChemicalPriority.occurrence? m [root,ligand] | throw (IO.userError "missing entry")
  let some site := ReturnDuplicateArm.capture? m start entry tail | throw (IO.userError "missing cut")
  let fullArm := RingAlkeneSphereAudit.arm? m [root] ligand
  unless fullArm == some site.both do throw (IO.userError "two-copy reconstruction differs from original arm")
  let result := RingAlkeneSphereAudit.scan (site.one site.piLabel) (site.one site.closureLabel)
  let sphere := if rep == .eq then none else some path.length
  unless result.sign == rep && result.sphere? == sphere do
    throw (IO.userError s!"wrong one-copy arm order or sphere after {path}")

#eval show IO Unit from do
  for rev in [false,true] do
    for heavy in [false,true] do
      for (r,arm) in [(8,8),(10,10)] do
        check (specimen r arm false none heavy rev) (0 :: ((List.range (r-1)).map (·+1)).reverse) 0 6 .eq .lt
      check (specimen 6 0 true none heavy rev) [1,2,3,4,5,0] 1 6 .eq .lt
      let pyr := specimen 6 0 true (some 5) heavy rev
      check pyr [1,2,3,4,5,0] 1 (13/2) .gt .gt
      check pyr [5,0,1,2,3,4] 5 (13/2) .lt .lt
      check pyr [2,1,0,5,4,3] 2 6 .eq .lt
  IO.println "24 graph/path presentations passed. Both-copy arms matched their production tables. Single-copy arms tied or first differed at sphere VI in pyridine. Leaf keys passed at both budgets under both observers."

end ReturnDuplicateReplay
