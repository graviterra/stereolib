import TetraStereo.Combinatorics.UniversalSpinSeam
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The binary code of a bipartite graph. Members are vertex labels that
agree along every edge and have zero sum separately on the two parts.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Lattice

def Code {X Y : Type} [Fintype X] [Fintype Y] (E : X → Y → Prop) :=
  {b : (X → ZMod 2) × (Y → ZMod 2) //
    (∀ i j, E i j → b.1 i = b.2 j) ∧ (∑ i, b.1 i) = 0 ∧ (∑ j, b.2 j) = 0}

end TetraStereo.Combinatorics.SpinReturn.Lattice
