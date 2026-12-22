import TetraStereo.Gaussian.ScalarCatalogue
import TetraStereo.Gaussian.ScalarMatrixRules

/-!
# Graviterra — the observation diagram without frame maps

Define the bare diagram by its universal property, with all weighted tests
as generators. It is contained in the diagram used to construct the
involution. This keeps the question about the bare observations separate
from the extra commutation with frame selectors.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable ScalarMatrixRules ScalarGenerated
variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

structure Contains (D : Old (V I u hu)) : Prop where
  linear : WithLinear D ℚ
  rankClosed : ScalarGenerated.Closed (ambient (model I u hu)) D
  scores : ∀ (B : Frames I) (p : Tests I), D.has (hat (testLabel B p Unit u hu))

variable (I)

def bare : Old (V I u hu) where
  has := fun P => ∀ D, Contains u hu D → D.has P
  full := fun D _ => D.full
  cap := fun hp hq D h => D.cap (hp D h) (hq D h)
  sub := by intro R T _ _ f P hp D h; exact D.sub f (hp D h)
  drop := fun hp D h => D.drop (hp D h)
  diag := fun D _ => D.diag

theorem contains_bare : Contains u hu (bare I u hu) where
  linear := ⟨fun q D h => h.linear.scalar q,fun D h => h.linear.sum⟩
  rankClosed := by
    intro J _ P hp app D h
    apply h.rankClosed hp
    intro ε hε
    obtain ⟨Q,hq,d⟩ := app ε hε
    exact ⟨Q,hq D h,d⟩
  scores := fun B p D h => h.scores B p

theorem contains_observed : Contains u hu (observed I u hu) where
  linear := ScalarGenerated.lin (data u hu (codes I))
  rankClosed := fun {_} [_] {_} => ScalarGenerated.closed (data u hu (codes I))
  scores := has_test u hu

variable {I} {K J : Type} [Fintype K] [Fintype J]
  {P Q : Set (K → V I u hu)}

omit [Fintype K] in
theorem bare_observed (hp : (bare I u hu).has P) : (observed I u hu).has P :=
  hp _ (contains_observed I u hu)

theorem bare_sum (hp : (bare I u hu).has P) (hq : (bare I u hu).has Q) :
    (bare I u hu).has (plus P Q) := ScalarMatrixRules.sum (contains_bare I u hu).linear hp hq

theorem bare_image (a : J → K → ℚ) (hp : (bare I u hu).has P) :
    (bare I u hu).has (matrix a '' P) := ScalarMatrixRules.image (contains_bare I u hu).linear a hp

theorem bare_preimage (a : K → J → ℚ) (hp : (bare I u hu).has P) :
    (bare I u hu).has (matrix a ⁻¹' P) :=
  ScalarMatrixRules.preimage (contains_bare I u hu).linear a hp

theorem bare_closed (hp : (ambient (model I u hu)).alg.has P)
    (app : ScalarClosed.Approximated (ranked (model I u hu)) (bare I u hu) P) :
    (bare I u hu).has P := (contains_bare I u hu).rankClosed hp app

theorem bare_inside : InAmbient (ambient (model I u hu)) (bare I u hu) :=
  fun {_} [_] {_} hp => incl (data u hu (codes I)) (bare_observed u hu hp)

theorem old_graph {c : Dyadic.Field2} {j : V I u hu ≃ₗ[ℚ] V I u hu}
    (w : Witness u hu (codes I) c j) {T : V I u hu → V I u hu}
    (hT : (bare I u hu).has (ScalarTerms.graph T)) (x : V I u hu) :
    j (T x) = T (j x) := w.commutes (bare_observed u hu hT) x

theorem old_fixed {c : Dyadic.Field2} {j : V I u hu ≃ₗ[ℚ] V I u hu}
    (w : Witness u hu (codes I) c j) (hp : (bare I u hu).has P) :
    (fun v => j ∘ v) '' P = P := w.setwise (bare_observed u hu hp)

#print axioms contains_bare
#print axioms contains_observed
#print axioms bare_sum
#print axioms bare_image
#print axioms bare_preimage
#print axioms bare_closed
#print axioms bare_inside
#print axioms old_fixed

end Graviterra.Gaussian
end
