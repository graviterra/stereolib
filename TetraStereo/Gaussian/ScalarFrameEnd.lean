import TetraStereo.Gaussian.ScalarFrameDiagonal
import TetraStereo.Gaussian.ScalarFrameFamily

/-!
# Graviterra — endomorphisms before and after naming the frame selectors

Every common adapted family lies inside the shared catalogue. For its
completed diagram, reassembling a tuple from constant blocks recovers
exactly its old membership. This proves both directions of the test
for an amplified endomorphism to preserve all predicates.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Hat.FiniteCopies Shear ScalarTerms ScalarTable Reconstruction
open Cycle (broadcast)
variable {A I J : Type} [Fintype I] [Nonempty I] [Fintype J] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} (c : Chart (model I u hu) I)
  [Module ℚ (V I u hu)] {D : Old (V I u hu)}

local notation "W" => V I u hu
local notation "R" => Module.End ℚ (V I u hu)

theorem Family.below_shared (F : Family A) (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)] :
    ScalarJoint.Contains (F.together I u hu).completed (shared u hu I) := by
  intro K _ P hp
  apply (F.together I u hu).minimal (raw u hu I).linear (raw u hu I).closed _ hp
  rintro _ ⟨a,rfl⟩
  have t := reduce u hu ((F.selected_together I u hu).sub
    ((F.together I u hu).seen _ ⟨a,rfl⟩))
  change (shared u hu I).has (amp (hat (testLabel (F.bases I (Family.constant I a))
    (F.weights I (Family.constant I a)) Unit u hu))) at t
  rw [F.split_test I u hu (Family.constant I a)] at t
  have q := (shared u hu I).pull Prod.fst t
  convert q using 1
  ext v
  exact ⟨fun h _ => h,fun h => h (Classical.arbitrary I)⟩

theorem repeat_mem {P : Set (J → V I u hu)} (hp : (shared u hu I).has P) (v : J → W) :
    v ∘ (Prod.fst : J × I → J) ∈ amp P ↔ v ∈ P := by
  rw [by_components u hu hp v]
  refine forall_congr' fun i => ?_
  have e : row i (v ∘ Prod.fst) = broadcast u hu i ∘ v := by
    classical
    funext j
    apply Cycle.ext_broadcast u hu
    intro d
    rw [inspect,comp_apply,comp_apply,Cycle.broadcast_twice]
  rw [e]

omit [Fintype J] in
theorem spread_diagonal (f : R) (v : J → W) :
    spread c (diagonal c f ∘ v) = f ∘ spread c v :=
  funext fun p => eval c f (v p.1) p.2

theorem section_mem {P : Set (J → V I u hu)} (hp : (shared u hu I).has P) (v : J → W) :
    sectionAt c ∘ v ∈ P ↔ v ∈ P := by
  have e : spread c (sectionAt c ∘ v) = v ∘ Prod.fst :=
    funext fun p => section_eval c _ p.2
  rw [← mem_spread c ((raw u hu I).inside hp),e,repeat_mem hp]

set_option synthInstance.maxHeartbeats 100000 in
omit [Fintype J] in
theorem diagonal_section (f : R) (v : J → W) :
    diagonal c f ∘ (sectionAt c ∘ v) = sectionAt c ∘ (f ∘ v) := by
  funext j
  change diagonal c f (sectionAt c (v j)) = sectionAt c (f (v j))
  apply (blocks c).injective
  funext i
  rw [eval,section_eval,section_eval]

theorem pass_up (s : Selection D) {f : R} (h : EndPreserves D f) :
    EndPreserves (pulled D) (diagonal c f) := by
  intro K _ P hp v hv
  have a := (pull_selection s).experiment_sub.old hp
  rw [← mem_spread c a,spread_diagonal]
  exact h hp _ ((mem_spread c a _).mpr hv)

theorem pass_down (sub : ScalarJoint.Contains D (shared u hu I))
    (up : ScalarJoint.Contains D (pulled D)) {f : R}
    (h : EndPreserves (pulled D) (diagonal c f)) : EndPreserves D f := by
  intro K _ P hp v hv
  have t := h (up hp) _ ((section_mem c (sub hp) v).mpr hv)
  rw [diagonal_section] at t
  exact (section_mem c (sub hp) _).mp t

theorem diagonal_iff (s : Selection D) (sub : ScalarJoint.Contains D (shared u hu I))
    (up : ScalarJoint.Contains D (pulled D)) (f : R) :
    EndPreserves (pulled D) (diagonal c f) ↔ EndPreserves D f :=
  ⟨pass_down c sub up,pass_up c s⟩

#print axioms Family.below_shared
#print axioms repeat_mem
#print axioms section_mem
#print axioms pass_up
#print axioms pass_down
#print axioms diagonal_iff

end Graviterra.Gaussian.Fold
end
