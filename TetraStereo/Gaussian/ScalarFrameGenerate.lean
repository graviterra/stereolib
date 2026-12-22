import TetraStereo.Gaussian.ScalarFramePrior
import TetraStereo.Gaussian.ScalarAlignFamily

/-!
# Graviterra — recovery of independent choices by naming broadcasts

If every component sees every input somewhere in the covariant family,
then adjoining broadcast graphs to those tests generates the independent
diagram. The result holds both before and after taking rank limits.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarTerms ScalarTable Reconstruction
open Cycle (broadcast mask)
variable {I A : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} {D : Old (V I u hu)}

theorem Broadcasts.selector (b : Broadcasts D) (e : Selector I) :
    D.has (ScalarTerms.graph (frame u hu e)) := by
  rw [← decodes (ScalarTerms.graph (frame u hu e))]
  exact ScalarMatrixRules.map_preimage (encode_label b) (Fold.selector u hu D e)

namespace Family
variable (F : Family A) (u hu)

def label (f : I → A) := hat (testLabel (F.bases I f) (F.weights I f) Unit u hu)

theorem components (f : I → A) (v : Unit → V I u hu) :
    v ∈ F.label u hu f ↔
    ∀ i, broadcast u hu i ∘ v ∈ F.label u hu (constant I (f i)) := by
  have a : encode v ∈ amp (F.label u hu f) ↔ v ∈ F.label u hu f := by
    change v ∈ decode (amp _) ↔ _
    rw [decodes]
  rw [← a]
  unfold label
  rw [F.split_test I u hu f]
  exact forall_congr' fun i => iff_of_eq (congrArg (· ∈ _)
    (show slice i (encode v) = broadcast u hu i ∘ v from funext fun j => encode_apply v (j,i)))

theorem single [DecidableEq I] (f : I → A) (v : Unit → V I u hu) (i : I) :
    mask u hu {i} ∘ v ∈ F.label u hu f ↔
    broadcast u hu i ∘ v ∈ F.label u hu (constant I (f i)) := by
  rw [F.components u hu f]
  have e : broadcast u hu i ∘ (mask u hu {i} ∘ v) = broadcast u hu i ∘ v :=
    funext fun _ => Cycle.at_mask u hu _ (Finset.mem_singleton_self _)
  refine ⟨fun h => e ▸ h i,fun h j => ?_⟩
  by_cases hj : j = i
  · subst j
    rwa [e]
  rw [show broadcast u hu j ∘ (mask u hu {i} ∘ v) = 0 from
    funext fun _ => Cycle.off_mask u hu _ (by simpa using hj)]
  exact (ambient _).zero ⟨_,rfl⟩

variable [Module ℚ (V I u hu)] {z : A → I → A}
  (onto : ∀ i, Surjective (fun a => z a i))
  (h : (F.coordinated u hu z).carries D) (b : Broadcasts D)

include onto h b
omit [Module ℚ (V I u hu)] in
theorem generate (f : I → A) : D.has (F.label u hu f) := by
  classical
  choose g hg using fun i => onto i (f i)
  have a := D.all (fun i => (act (mask u hu {i}) Unit) ⁻¹' F.label u hu (z (g i)))
    (fun i => ScalarMatrixRules.map_preimage (act_has (X := mask u hu {i})
      (b.selector _)) (h _ ⟨g i,rfl⟩))
  convert a using 1
  ext v
  rw [F.components u hu f]
  refine forall_congr' fun i => ?_
  change _ ↔ mask u hu {i} ∘ v ∈ F.label u hu (z (g i))
  rw [F.single u hu _ v i,show z (g i) i = f i from hg i]

theorem generate_finite (l : WithLinear D ℚ) : ScalarJoint.Contains (F.prior I u hu) D := by
  refine F.least I u hu l ?_ b
  rintro _ ⟨a,rfl⟩
  exact F.generate u hu onto h b (constant I a)

theorem generate_closed (l : WithLinear D ℚ) (cl : ScalarGenerated.Closed (ambient (model I u hu)) D) :
    ScalarJoint.Contains (F.many I u hu) D := by
  refine F.least_closed I u hu l cl ?_ b
  rintro _ ⟨a,rfl⟩
  exact F.generate u hu onto h b (constant I a)

#print axioms components
#print axioms single
#print axioms generate
#print axioms generate_finite
#print axioms generate_closed

end Family
end Graviterra.Gaussian.Fold
end
