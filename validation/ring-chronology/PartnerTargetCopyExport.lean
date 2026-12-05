import PartnerDicationAdmission

/-! Export the actual expanded dications, physical parity frames and both Lean
policy readings for independent double-bond digraph construction experiments. -/
namespace PartnerTargetCopyExport
open TetraStereo.OneCenter TetraStereo.Engine PartnerRingTopology
open private geom from PartnerDepth
open private block from CoreCopyControl

private def exportCases : IO Unit := do
  for n in [0,3,6] do
    for high in [false,true] do
      let m := molecularGraph n true high
      let saved := geom m n
      for mirror in [false,true] do
        let g := if mirror then ⟨saved.positions.map CartesianPoint3.reflectX⟩ else saved
        let halogen := if high then "Br" else "F"
        let orientation := if mirror then "reflected" else "saved"
        block s!"ring{2*n+10}-{halogen}-{orientation}" m g [2] (start n false)
          (PartnerHalogenSpheres.alkeneArm n+n+2)

#eval exportCases
end PartnerTargetCopyExport
