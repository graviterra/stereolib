import TetraStereo.Gaussian.ScalarFrameTransfer
import TetraStereo.Gaussian.ScalarAllOperators

/-!
# Graviterra — the exchange verdict is independent of the extra frame tests

On the original 168 components a similarity to an ordinary scalar over
the completed shared tests alone implies existence of a full exchange.
This is an existence statement. The similarity one starts with need
not preserve every additional predicate.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarTerms ScalarTable ScalarIteration ScalarChain
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)]
  {X Y : V I u hu →+ V I u hu} {D : Old (V I u hu)}

namespace View
variable (s : View D)
include s

theorem scores (h : Uniform X) (g : Uniform Y)
    (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X))
    (hy : (ambient (model I u hu)).alg.has (ScalarTerms.graph Y)) :
    Agrees (ranked (model I u hu)) D X Y ↔
      Agrees (ranked (model I u hu)) (observed I u hu) X Y := by
  refine ⟨fun a => (agreements u hu h g hx hy).mpr ?_,
    fun a {_ _ _} [_] [_] [_] {_} p => a (s.sub p)⟩
  exact fun {_ _ _} [_] [_] [_] {_} p => a (s.above p)

theorem orbit_iff (h : Uniform X)
    (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X)) :
    SameOldOrbit D (shear I u hu) X ↔ SameOldOrbit (observed I u hu) (shear I u hu) X := by
  have b : View (observed I u hu) := full_view
  rw [same_iff_scores s.arithmetic s.linear s.closed s.admissible_shear hx,
    same_iff_scores b.arithmetic b.linear b.closed b.admissible_shear hx]
  have e := b.admissible_shear
  exact s.scores (uniform_of_preserves u hu e.keep) h e.graph hx

theorem ordinary (c : Dyadic.Field2) :
    SameOldOrbit D (shear I u hu) (action I u hu c) ↔ good I u hu c :=
  (s.orbit_iff (ordinary_uniform u hu c) ((experiment I u hu).ordinary.has c)).trans
    (orbit_iff_good I u hu c)

theorem exception : excluded D = exceptional I u hu := by
  ext c
  exact (s.ordinary c).not.trans Iff.rfl

theorem visible_exact (c : Dyadic.Field2) :
    D.has (ScalarTerms.graph (action I u hu c)) ↔ c ∈ visible I u hu :=
  (s.graphs (ordinary_uniform u hu c)).trans (visible_iff I u hu c).symm

end View

open Seven
theorem seven (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) (c : Dyadic.Field2) :
    letI := scalars Γ u hu
    (SameOldOrbit (shared u hu Γ) (Seven.U u hu) (M u hu c) ↔ ∃ j, Solution u hu c j) ∧
    (SameOldOrbit (bare Γ u hu) (Seven.U u hu) (M u hu c) ↔ ∃ j, Solution u hu c j) ∧
    (∀ D : Old (W u hu), View D → excluded D = exceptional Γ u hu) := by
  letI := scalars Γ u hu
  exact ⟨(shared_view.ordinary c).trans (solution_iff u hu c).symm,
    (bare_view.ordinary c).trans (solution_iff u hu c).symm,fun _ s => s.exception⟩

#print axioms View.scores
#print axioms View.orbit_iff
#print axioms View.ordinary
#print axioms View.exception
#print axioms seven

end Graviterra.Gaussian.Fold
end
