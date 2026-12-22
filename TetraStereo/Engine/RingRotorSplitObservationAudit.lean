import TetraStereo.Engine.RingRotorSplitArcMarginal
import TetraStereo.Engine.RingRotorSplitArcRice
import TetraStereo.Engine.RingRotorSplitBiasNewLikelihood
import TetraStereo.Engine.RingRotorSplitBiasNewTransfer
import TetraStereo.Engine.RingRotorSplitExtensionAudit
import TetraStereo.Engine.RingRotorSplitMissing
import TetraStereo.Engine.RingRotorSplitRetroFiltration

/-! # Theorem and axiom audit including hindsight, drift, velocity and unknown starts -/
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
  unless modules == 399 && proofs > 0 do
    throwError "Unexpected coverage of {modules} modules and {proofs} theorem entries"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for axName in state.axioms do
    unless allowed.contains axName do
      throwError "Unexpected theorem dependency {axName}"
  logInfo m!"Checked {proofs} theorem entries in {modules} local modules. Axioms {state.axioms}"
