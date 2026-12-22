import TetraStereo.Gaussian.HatDoubleModel
import TetraStereo.Gaussian.HatTable

/-!
# Graviterra — one simultaneous self-doubling of the arithmetic model

A single rational linear equivalence with the square tests every finite
arithmetic predicate componentwise. This includes all the graphs in the
arithmetic table in all arities at once.
-/

noncomputable section
namespace Graviterra.Hat

open Function Set Cardinal ScalarTerms
open scoped Cardinal

theorem double_ambient {V K : Type} [AddCommGroup V] [Field K] [Module K V]
    {κ : Cardinal.{0}} {W : ScalarMeets.Space V κ} (H : Ambient W)
    (hK : WithLinear H.alg K) (hκ : ℵ₀ < κ) (size : #(V ⊕ (V × V)) ≤ κ) :
    ∃ g : V ≃ₗ[K] V × V, ∀ {I : Type} [Fintype I] {P : Set (I → V)},
      H.alg.has P → ∀ v, v ∈ P ↔ ScalarExchange.onBoth P (g ∘ v) := by
  let F := fun _ : Bool => (id : V → V)
  have h : Facts H H.alg F := by
    refine ⟨?_,?_,?_⟩
    · intro I _ P hp
      exact hp
    · intro b
      exact H.alg.diag
    intro n P _
    rfl
  let D := paired h
  obtain ⟨g,hg⟩ := Double.lift (ScalarPairs.linear D K (lin K h hK)) hκ size
  refine ⟨g,?_⟩
  intro I _ P hp
  let p : ScalarPairs.Pred D I := ⟨fun _ => P,fun [_] => old H.alg F hp⟩
  exact hg p

variable (S : System) [Module ℚ (Space S)]

theorem double :
    ∃ g : Space S ≃ₗ[ℚ] Space S × Space S,
      ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, (ambient S).alg.has P →
        ∀ v, v ∈ P ↔ ScalarExchange.onBoth P (g ∘ v) := by
  apply double_ambient (ambient S) (linear S) aleph0_lt_continuum
  simp [mk_sum,mk_prod,card_space]

/-- The chosen isomorphism works for every named graph simultaneously. -/
theorem double_graphs :
    ∃ g : Space S ≃ₗ[ℚ] Space S × Space S,
      (∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, (ambient S).alg.has P →
        ∀ v, v ∈ P ↔ ScalarExchange.onBoth P (g ∘ v)) ∧
      ∀ T : Space S → Space S, (ambient S).alg.has (graph T) →
        ∀ x, g (T x) = ScalarExchange.double T (g x) := by
  obtain ⟨g,hg⟩ := double S
  refine ⟨g,hg,?_⟩
  intro T hT x
  have h := (hg hT (ScalarLift.pair x (T x))).mp rfl
  change T (g x).1 = (g (T x)).1 ∧ T (g x).2 = (g (T x)).2 at h
  exact Prod.ext h.1.symm h.2.symm

#print axioms double_ambient
#print axioms double
#print axioms double_graphs

end Graviterra.Hat
