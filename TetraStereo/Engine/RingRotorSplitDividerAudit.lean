import TetraStereo.Engine.RingRotorSplitCoverageAudit
import TetraStereo.Engine.RingRotorSplitDonskerCrossing
import TetraStereo.Engine.RingRotorSplitDonskerDual
import TetraStereo.Engine.RingRotorSplitDonskerGains
import TetraStereo.Engine.RingRotorSplitDonskerSign
import TetraStereo.Engine.RingRotorSplitDonskerStopping
import TetraStereo.Engine.RingRotorSplitDonskerMaximum
import TetraStereo.Engine.RingRotorSplitMatrixBinExpect
import TetraStereo.Engine.RingRotorSplitMatrixAngleFitted
import TetraStereo.Engine.RingRotorSplitMatrixAngleOne
import TetraStereo.Engine.RingRotorSplitCaptureDivide

/-! # Joint audit for the switch and likelihood estimates -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut proofs := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if `TetraStereo |>.isPrefixOf modName then
      modules := modules + 1
      for decl in data.constants do
        match decl with
        | .axiomInfo _ => throwError "Local axiom {decl.name}"
        | .thmInfo _ =>
          unless (env.find? decl.name).isSome do
            throwError "Inaccessible theorem {decl.name}"
          proofs := proofs + 1
          state := (((CollectAxioms.collect decl.name).run env).run state).2
        | _ => pure ()
  unless modules == 1155 && proofs > 0 do
    throwError "Unexpected coverage of {modules} modules and {proofs} theorem entries"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for axName in state.axioms do
    unless allowed.contains axName do
      throwError "Unexpected theorem dependency {axName}"
  logInfo m!"Checked {proofs} theorem entries in {modules} local modules. Axioms {state.axioms}"
