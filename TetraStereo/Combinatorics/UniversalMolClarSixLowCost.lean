import TetraStereo.Combinatorics.UniversalMolClarSixJointRecovery

/-! # Sharp costs for the initial four-site measurements

Even given full Z and all three-site reduced matrices, recovering
the first 30 or the first 33 scalar measurements cannot be done
using fewer arbitrary adaptive real-linear queries. The same real
mixture witnesses both lower bounds.
-/
namespace TetraStereo.Clar.Patch50
open Six Quantum Cell Parity
open scoped Classical
noncomputable section

namespace Cell

def Obtains (target : Instance → Prop) (P : Plan Reading) :=
  ∀ A, Rival A → UpTo 3 center A →
    Plan.record (answers center) P = Plan.record (answers A) P → target A

theorem prefix_bound {P : Plan Reading} {target : Instance → Prop} (ok : Obtains target P)
    {k : ℕ} {f : Fin k → Reading} (finish : Resolves target f) :
    39 ≤ (Plan.visited (answers center) P).card + k := by
  let S := Plan.visited (answers center) P
  let g : ↥S ⊕ Fin k → Reading := Sum.elim (fun i => i.val) f
  have r : Resolves (UpTo 3 center) g := by
    intro A h u hit
    apply finish A h _ (fun i => hit (.inr i))
    apply ok A h u
    exact (Plan.record_iff _ _ _).mpr fun i hi => hit (.inl ⟨i,hi⟩)
  simpa [supplementCost] using Cell.lower_at r

end Cell

theorem FixedPair.minimum {P : Plan Reading} (ok : Obtains (Hits FixedPair.first30 center) P) :
    30 ≤ (Plan.visited (answers center) P).card := by
  have finish : Resolves (Hits FixedPair.first30 center)
      (fun i => probe (matrix (FixedPair.lastNine i))) := by
    rintro A ⟨_,a,_,z⟩ h q
    exact FixedPair.adequate (drawn _) a z (FixedPair.complete_head (drawn _) a z h)
      (fun i => probe_eq (q i))
  have h := prefix_bound ok finish
  omega

theorem Joint.minimum {P : Plan Reading} (ok : Obtains (Hits Joint.head center) P) :
    33 ≤ (Plan.visited (answers center) P).card := by
  have finish : Resolves (Hits Joint.head center)
      (fun i => probe (matrix (Joint.last i))) := by
    rintro A ⟨_,a,_,z⟩ h q
    exact Joint.after_four (drawn _) a z
      ((Joint.parts (drawn _) a z (le_refl 4) (by decide)).mpr h) (fun i => probe_eq (q i))
  have h := prefix_bound ok finish
  omega

assert_kernel_only FixedPair.minimum
assert_kernel_only Joint.minimum
end
end TetraStereo.Clar.Patch50
