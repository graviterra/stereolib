import TetraStereo.Engine.RingRotorSplitVerification
import TetraStereo.Engine.RingRotorSplitConcaveSpeed
import TetraStereo.Engine.RingRotorSplitExtremaRank
import TetraStereo.Engine.RingRotorSplitPoissonBiasCurve
import TetraStereo.Engine.RingRotorSplitPoissonCheck
import TetraStereo.Engine.RingRotorSplitPoissonMeshTail
import TetraStereo.Engine.RingRotorSplitSwitchOrderWitness
import TetraStereo.Engine.RingRotorSplitSwitchPlateau
import TetraStereo.Engine.RingRotorSplitSwitchTilt
import TetraStereo.Engine.RingRotorSplitWienerConditional
import TetraStereo.Engine.RingRotorSplitWienerProductIndep

/-!
# Combined audit of the launch, switching and order proofs

Inspect every imported local theorem, including private and generated proofs.
The shared traversal uses Lean's axiom collector with one visited set. This
source-level check complements the separate replay of the compiled modules.
-/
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
  unless modules == 242 && proofs > 0 do
    throwError "Unexpected coverage of {modules} modules and {proofs} theorem entries"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for axName in state.axioms do
    unless allowed.contains axName do
      throwError "Unexpected theorem dependency {axName}"
  logInfo m!"Checked {proofs} theorem entries in {modules} local modules. Axioms {state.axioms}"
