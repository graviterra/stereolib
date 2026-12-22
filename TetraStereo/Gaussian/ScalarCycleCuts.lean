import TetraStereo.Gaussian.ScalarCycleDensity
import TetraStereo.Gaussian.ScalarVisible
import TetraStereo.Gaussian.ScalarEmbedding

/-!
# Graviterra — all tests shared by the copies

Here the frame at each depth and the entire real score test are arbitrary
but common to every component. The diagram is generated from these cuts
by the old rational operations and rank closure. Partial component maps
preserve the predicates. Their graphs are not adjoined as observations.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain
variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies n) u hu)]

abbrev Sensor := ((m : ℕ) → Frame (depth m)) × (ℕ → Shear.Test)
def commonFrames (a : Sensor) : Frames (Copies n) := fun m _ => a.1 m
def commonTests (a : Sensor) : Tests (Copies n) := fun m _ => a.2 m

def raw := selected u hu (commonFrames n) (commonTests n)
def shared := (raw n u hu).completed

theorem common (a : Sensor) : (shared n u hu).has
    (hat (testLabel (commonFrames n a) (commonTests n a) Unit u hu)) :=
  (raw n u hu).seen _ ⟨a,rfl⟩

theorem keep (e : Selector (Copies n)) : Preserves (shared n u hu) (frame u hu e) := by
  apply ((raw n u hu).arithmetic_preserves (Reconstruction.asLinear (frame u hu e))
    (has_graph _ (frameStage u hu e))).mp
  rintro _ ⟨a,rfl⟩ _ ⟨f,hf,rfl⟩
  refine ⟨fun m w j i => (e i).elim 0 (f m w j),?_,rfl⟩
  intro m w j i
  change (e i).elim 0 (f m w j) ∈
    (tested (commonFrames n a) (commonTests n a) m i).upper
  cases e i with
  | none => exact AddSubgroup.zero_mem _
  | some k => exact hf m w j k

theorem shift_keeps : Preserves (shared n u hu) (shift u hu n) :=
  keep n u hu (fun i => some (finRotate _ i))

theorem passes : ScalarIteration.Density (shared n u hu) (shift u hu n) n :=
  density (raw n u hu).inside (keep n u hu)

theorem inside_observed {J : Type} [Fintype J] {P : Set (J → V (Copies n) u hu)}
    (hp : (shared n u hu).has P) : (observed (Copies n) u hu).has P :=
  bare_observed u hu (selected_le u hu (commonFrames n) (commonTests n) hp)

theorem reference : Admissible (shared n u hu) (shear (Copies n) u hu) := by
  have h : Admissible (observed (Copies n) u hu) (shear (Copies n) u hu) := by
    simpa only [Cubic.orbit,pow_zero,pow_one] using ScalarChain.admissible
      (experiment (Copies n) u hu) (contains_observed (Copies n) u hu).linear
  exact ⟨h.graph,fun {_} [_] {_} hp => h.keep (inside_observed n u hu hp),
    fun {_ _} [_] [_] {_ _} hp hz => h.avoids (inside_observed n u hu hp)
      (inside_observed n u hu hz)⟩

#print axioms common
#print axioms keep
#print axioms shift_keeps
#print axioms passes
#print axioms reference

end Graviterra.Gaussian.Cycle
end
