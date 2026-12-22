import TetraStereo.Gaussian.ScalarFrameTransfer

/-!
# Graviterra — the frame construction for an arbitrary sensor family

Select a family of weighted tests on one component. One diagram
uses a common choice on all components. The other allows independent
choices and all partial selectors. Neither requires countability of
the given tests.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarTerms ScalarTable
variable {I A J : Type} [Fintype I] [Nonempty I] [Fintype J]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  {D : Old (V I u hu)}

theorem pulled_closed (inside : InAmbient (ambient (model I u hu)) D)
    (cl : ScalarGenerated.Closed (ambient (model I u hu)) D) :
    ScalarGenerated.Closed (ambient (model I u hu)) (pulled D) := by
  intro K _ P hp app
  apply cl (arithmetic hp)
  intro ε hε
  have a : 0 < (Fintype.card I : ℝ) := by positivity
  obtain ⟨Q,hq,d⟩ := app _ (div_pos hε a)
  have b : (ambient (model I u hu)).alg.has Q := by
    rw [← decodes Q]
    exact ScalarMatrixRules.map_preimage
      (show (ambient (model I u hu)).alg.has (plot (encode (J := K))) by
        letI := scalars I u hu
        exact (experiment I u hu).old (encode_graph u hu)) (inside hq)
  refine ⟨amp Q,hq,?_⟩
  rw [dist_scale hp b,mul_comm]
  exact (lt_div_iff₀ a).mp d

variable [Module ℚ (V I u hu)]
theorem pull_selection (s : Selection D) : Selection (pulled D) := by
  refine ⟨?_,linear D s.linear,pulled_closed s.experiment_sub.old s.closed⟩
  intro K _ P hp
  rw [← decodes P]
  exact ScalarMatrixRules.map_preimage (encode_graph u hu) (s.sub hp)

structure Family (A : Type) where
  basis : A → (n : ℕ) → Frame (depth n)
  test : A → ℕ → Shear.Test

namespace Family
variable (F : Family A) (I u hu)

def bases (f : I → A) : Frames I := fun n i => F.basis (f i) n
def weights (f : I → A) : Tests I := fun n i => F.test (f i) n

def constant (a : A) := fun _ : I => a

def together := selected u hu (F.bases I ∘ constant I) (F.weights I ∘ constant I)
def many := pulled (F.together I u hu).completed

theorem selected_together : Selection (F.together I u hu).completed :=
  choose_tests u hu _ _

theorem selected_many : Selection (F.many I u hu) :=
  pull_selection (F.selected_together I u hu)

omit [Module ℚ (V I u hu)] in
theorem split_test (f : I → A) :
    amp (hat (testLabel (F.bases I f) (F.weights I f) Unit u hu)) =
      {v | ∀ i, slice i v ∈ hat (testLabel (F.bases I (constant I (f i)))
        (F.weights I (constant I (f i))) Unit u hu)} := by
  rw [← hat_copy]
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩ i
    exact ⟨fun n w j d => z n w (j,i) d,fun n w j d => hz n w d j i,rfl⟩
  intro h
  choose z hz e using (show ∀ i, ∃ z, (∀ n w, z n w ∈
    testLabel (F.bases I (constant I (f i))) (F.weights I (constant I (f i))) Unit u hu n) ∧
      vector _ _ z = slice i v from h)
  exact ⟨fun n w p => z p.2 n w p.1,fun n w d j i => hz i n w j d,
    funext fun p => congrFun (e p.2) p.1⟩

theorem different (f : I → A) :
    (F.many I u hu).has (hat (testLabel (F.bases I f) (F.weights I f) Unit u hu)) := by
  change (F.together I u hu).completed.has (amp _)
  rw [F.split_test I u hu f]
  refine (F.together I u hu).completed.all (fun i => {v | slice i v ∈ hat
    (testLabel (F.bases I (constant I (f i))) (F.weights I (constant I (f i))) Unit u hu)}) ?_
  exact fun i => (F.together I u hu).completed.pull (fun j => (j,i))
    ((F.together I u hu).seen _ ⟨f i,rfl⟩)

theorem contains : ScalarJoint.Contains (F.together I u hu).completed (F.many I u hu) := by
  intro K _ P hp
  have s := F.selected_many I u hu
  apply (F.together I u hu).minimal s.linear s.closed _ hp
  rintro _ ⟨a,rfl⟩
  exact F.different I u hu (constant I a)

theorem frames (e : Selector I) : (F.many I u hu).has (ScalarTerms.graph (frame u hu e)) :=
  selector u hu (F.together I u hu).completed e

#print axioms pull_selection
#print axioms selected_many
#print axioms split_test
#print axioms different
#print axioms contains
#print axioms frames

end Family
end Graviterra.Gaussian.Fold
end
