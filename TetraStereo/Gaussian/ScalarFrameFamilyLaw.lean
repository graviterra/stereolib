import TetraStereo.Gaussian.ScalarFrameFamily
import TetraStereo.Gaussian.ScalarRealPoint

/-!
# Graviterra — what a common family knows about ordinary scalar targets

Upgrading the common tests to independent component tests and partial
selectors leaves every ordinary scalar profile unchanged. This applies
to the actual set of adapted readings even if it is a proper subset
of the catalogue used for the uniform exchange theorem.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarTerms ScalarTable ScalarIteration ScalarChain
variable {I A : Type} [Fintype I] [Nonempty I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  [Module ℚ (V I u hu)] {D E : Old (V I u hu)}

def profile (D : Old (V I u hu)) (c : Dyadic.Field2) :=
  History.curve D (action I u hu c)

theorem profile_mono (s : Selection D) (b : Selection E) (inc : ScalarJoint.Contains D E)
    (c : Dyadic.Field2) : profile D c ≤ profile E c := by
  have h := s.experiment_sub
  have g := b.experiment_sub
  intro q
  unfold profile
  rcases le_total q 1 with a|a
  · rw [History.vanish h.old s.closed (h.keepC c) _ a,
      History.vanish g.old b.closed (g.keepC c) _ a]
  obtain ⟨n,t,ht,rfl⟩ := History.split_length a
  exact (History.upper_iff h.old s.closed (h.ordinary.has c) (h.keepC c) ht).mpr
    fun _ p => History.test_le g.old b.closed (g.ordinary.has c) (g.keepC c) ht (inc p)

namespace Family
variable (F : Family A) (I u hu)

theorem same_profile (c : Dyadic.Field2) :
    profile (F.together I u hu).completed c = profile (F.many I u hu) c := by
  have s := F.selected_together I u hu
  have b := F.selected_many I u hu
  have h := s.experiment_sub
  have g := b.experiment_sub
  apply le_antisymm (profile_mono s b (F.contains I u hu) c)
  intro q
  unfold profile
  rcases le_total q 1 with a|a
  · rw [History.vanish h.old s.closed (h.keepC c) _ a,
      History.vanish g.old b.closed (g.keepC c) _ a]
  obtain ⟨n,t,ht,rfl⟩ := History.split_length a
  apply (History.upper_iff g.old b.closed (g.ordinary.has c) (g.keepC c) ht).mpr
  intro P hp
  have f := History.per_input (h.ordinary.has c) ht h.old s.closed (h.keepC c)
    ((F.together I u hu).completed.pull (flat I (n+1)) hp)
  change profit (action I u hu c) t (repeatTest P) ≤ _ at f
  rw [repeat_profit (ordinary_uniform u hu c) (g.ordinary.has c) (g.old hp)] at f
  exact le_of_mul_le_mul_left f (by positivity)

end Family

variable (s : Selection D) (b : Selection E) {c : Dyadic.Field2}
  (e : profile D c = profile E c)
include s b e

theorem same_law :
    History.law D (action I u hu c) s.experiment_sub.old s.closed (s.experiment_sub.keepC c) =
    History.law E (action I u hu c) b.experiment_sub.old b.closed (b.experiment_sub.keepC c) := by
  have f := History.real_law s.experiment_sub.old s.closed (s.experiment_sub.keepC c)
  unfold profile at e
  rw [e] at f
  exact f.unique (History.real_law _ _ _)

theorem same_exclusion : c ∈ excluded D ↔ c ∈ excluded E := by
  have h := s.experiment_sub
  have g := b.experiment_sub
  change ¬ SameOldOrbit D (shear I u hu) (action I u hu c) ↔
    ¬ SameOldOrbit E (shear I u hu) (action I u hu c)
  rw [s.orbit,b.orbit,History.avoids_iff h.old s.closed s.linear (h.ordinary.has c) (h.keepC c),
    History.avoids_iff g.old b.closed b.linear (g.ordinary.has c) (g.keepC c),
    same_law s b e]

theorem same_graph : D.has (ScalarTerms.graph (action I u hu c)) ↔
    E.has (ScalarTerms.graph (action I u hu c)) := by
  have h := s.experiment_sub
  have g := b.experiment_sub
  rw [History.graph_iff h.old s.closed s.linear (h.ordinary.has c) (h.keepC c),
    History.graph_iff g.old b.closed b.linear (g.ordinary.has c) (g.keepC c),
    same_law s b e]

#print axioms profile_mono
#print axioms Family.same_profile
#print axioms same_law
#print axioms same_exclusion
#print axioms same_graph

end Graviterra.Gaussian.Fold
end
