import TetraStereo.Gaussian.ScalarAlign
import TetraStereo.Gaussian.ScalarRetagProfile
import TetraStereo.Gaussian.ScalarFrameFamilyLaw

/-!
# Graviterra — co-varying a family of readings

One arithmetic change of coordinates aligns a common family with
the co-varying one. Each ordinary scalar commutes with the change
of coordinates, hence has identical real profiles in both diagrams.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold.Family

open Function Set Hat Shear ScalarTerms ScalarTable ScalarIteration Align
variable {I A : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)]
  (F : Family A) (z : A → I → A) (R : Frames I)

structure Aligned : Prop where
  weight : ∀ a i n, F.test (z a i) n = F.test a n
  frame : ∀ a n i, (F.basis (z a i) n).parity =
    (combine (R n i) (F.basis a n)).parity

variable (u hu)
def coordinated := selected u hu (F.bases I ∘ z) (F.weights I ∘ z)
theorem selected_coords : Selection (F.coordinated u hu z).completed :=
  choose_tests u hu _ _

theorem into_many :
    ScalarJoint.Contains (F.coordinated u hu z).completed (F.many I u hu) := by
  intro K _ P hp
  have s := F.selected_many I u hu
  apply (F.coordinated u hu z).minimal s.linear s.closed _ hp
  rintro _ ⟨a,rfl⟩
  exact F.different I u hu (z a)

namespace Aligned
variable {F z R} (h : F.Aligned z R)
include h

omit [Module ℚ (V I u hu)] in
theorem raw (a : A) :
    Retag.pull (change u hu R)
      (hat (testLabel (F.bases I (z a)) (F.weights I (z a)) Unit u hu)) =
    hat (testLabel (F.bases I (constant I a)) (F.weights I (constant I a)) Unit u hu) := by
  have e : F.weights I (z a) = F.weights I (constant I a) :=
    funext fun n => funext fun i => h.weight a i n
  rw [e]
  exact aligns u hu R _ _ _ _ (h.frame a)

variable {J : Type} [Fintype J] {P : Set (J → V I u hu)}
theorem down (hp : (F.coordinated u hu z).completed.has P) :
    (F.together I u hu).completed.has (Retag.pull (change u hu R) P) := by
  let D := F.together I u hu
  refine Retag.generated (graph_change u hu R) (F.coordinated u hu z)
    D.inside D.closed D.linear ?_ hp
  rintro _ ⟨a,rfl⟩
  change D.completed.has (Retag.pull (change u hu R)
    (hat (testLabel (F.bases I (z a)) (F.weights I (z a)) Unit u hu)))
  rw [h.raw u hu a]
  exact D.seen _ ⟨a,rfl⟩

set_option synthInstance.maxHeartbeats 80000 in
theorem up (hp : (F.together I u hu).completed.has P) :
    (F.coordinated u hu z).completed.has (Retag.pull (change u hu R).symm P) := by
  let D := F.coordinated u hu z
  refine Retag.generated (graph_back u hu R) (F.together I u hu)
    D.inside D.closed D.linear ?_ hp
  rintro _ ⟨a,rfl⟩
  change D.completed.has (Retag.pull (change u hu R).symm
    (hat (testLabel (F.bases I (constant I a)) (F.weights I (constant I a)) Unit u hu)))
  rw [← h.raw u hu a,Retag.undo]
  exact D.seen _ ⟨a,rfl⟩

theorem profiles (c : Dyadic.Field2) :
    profile (F.coordinated u hu z).completed c = profile (F.together I u hu).completed c := by
  let D := F.together I u hu
  let E := F.coordinated u hu z
  have a := (F.selected_together I u hu).experiment_sub
  have b := (F.selected_coords u hu z).experiment_sub
  have t := central_ordinary I u hu c
  exact le_antisymm
    (Retag.profile_le (graph_change u hu R) (fun x => (t.2 _ (graph_change u hu R) x).symm)
      D.inside D.closed E.inside E.closed t.1 (a.keepC c) t.1 (b.keepC c) (h.down u hu))
    (Retag.profile_le (graph_back u hu R) (fun x => (t.2 _ (graph_back u hu R) x).symm)
      E.inside E.closed D.inside D.closed t.1 (b.keepC c) t.1 (a.keepC c) (h.up u hu))

theorem rigidity (c : Dyadic.Field2) :
    profile (F.coordinated u hu z).completed c = profile (F.many I u hu) c :=
  (h.profiles u hu c).trans (F.same_profile I u hu c)

#print axioms into_many
#print axioms raw
#print axioms down
#print axioms up
#print axioms profiles
#print axioms rigidity

end Aligned
end Graviterra.Gaussian.Fold.Family
end
