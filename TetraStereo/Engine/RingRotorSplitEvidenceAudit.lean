import TetraStereo.Engine.RingRotorSplitArcMarked
import TetraStereo.Engine.RingRotorSplitArcRice
import TetraStereo.Engine.RingRotorSplitArcSufficient
import TetraStereo.Engine.RingRotorSplitBiasNewOffsetScore
import TetraStereo.Engine.RingRotorSplitBiasNewTransfer
import TetraStereo.Engine.RingRotorSplitMatrixGram
import TetraStereo.Engine.RingRotorSplitMissing
import TetraStereo.Engine.RingRotorSplitObservationAudit
import TetraStereo.Engine.RingRotorSplitRetroSaturation
import TetraStereo.Engine.RingRotorSplitStorageEquiv

/-! # Joint audit including ordered recovery, thinning and erasures -/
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
  unless modules == 484 && proofs > 0 do
    throwError "Unexpected coverage of {modules} modules and {proofs} theorem entries"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for axName in state.axioms do
    unless allowed.contains axName do
      throwError "Unexpected theorem dependency {axName}"
  logInfo m!"Checked {proofs} theorem entries in {modules} local modules. Axioms {state.axioms}"
