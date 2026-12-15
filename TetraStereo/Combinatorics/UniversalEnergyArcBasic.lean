import TetraStereo.KernelOnly
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A uniform small-connected-set condition

Arbitrarily small distances between the input points are allowed to
require even smaller thresholds. No paths in the connecting sets are
assumed.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

variable {X : Type} [MetricSpace X]

def SmallConnected (K : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ∃ S : Set X, S ⊆ K ∧ IsPreconnected S ∧ x ∈ S ∧ y ∈ S ∧
        ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ ε

end TetraStereo.Combinatorics.Universal.Energy
