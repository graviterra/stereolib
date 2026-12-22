import TetraStereo.Gaussian.HatDualAction
import TetraStereo.Gaussian.HatPower
import TetraStereo.Gaussian.HatOperatorRank
import TetraStereo.Gaussian.HatFunctions

/-!
# Graviterra — all countable rational algebras act on the arithmetic model

For each nontrivial unital rational algebra of admissible cardinality
we realize a faithful action preserving every arithmetic predicate by
inclusion. In this action the operators with arithmetic graphs are
exactly the rational scalars. The algebra need not be commutative.
-/

noncomputable section
namespace Graviterra.Hat

open Function Set Cardinal ScalarTerms
open scoped Cardinal

variable (S : System) [Module ℚ (Space S)] (A : Type) [Ring A] [Algebra ℚ A] [Nontrivial A]

def Invisible (ρ : A →ₐ[ℚ] Module.End ℚ (Space S)) : Prop :=
  Injective ρ ∧
  (∀ a : A, ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, (ambient S).alg.has P →
    ∀ x ∈ P, ρ a ∘ x ∈ P) ∧
  (∀ a : A, (ambient S).alg.has (graph (ρ a)) ↔ ∃ q : ℚ, algebraMap ℚ A q = a)

theorem dual_action (hA : 2 ^ #A ≤ 𝔠) :
    ∃ ρ : A →ₐ[ℚ] Module.End ℚ (Space S), Invisible S A ρ := by
  let J := Module.Free.ChooseBasisIndex ℚ A
  let b : Module.Basis J ℚ A := Module.Free.chooseBasis ℚ A
  have hJ : 2 ^ #J ≤ 𝔠 := (power_le_power_left two_ne_zero
    (mk_le_of_injective b.injective)).trans hA
  obtain ⟨g,hg⟩ := (copies_iff S J).mpr ⟨b.index_nonempty,hJ⟩
  let e : Space S ≃ₗ[ℚ] (A →ₗ[ℚ] Space S) := g.trans (b.constr ℚ)
  have he (x : Space S) (j : J) : e x (b j) = g x j := b.constr_basis ℚ _ _
  have keep (L : Module.End ℚ A) {I : Type} [Fintype I] {P : Set (I → Space S)}
      (hP : (ambient S).alg.has P) (x : I → Space S) (hx : x ∈ P) :
      Dual.act e L ∘ x ∈ P := by
    obtain ⟨Q,rfl⟩ := hP
    apply Dual.preserve e b (subspace S Q) _ L x hx
    intro v
    simp only [he]
    exact hg (P := hat Q) ⟨Q,rfl⟩ v
  letI := space_nontrivial S
  refine ⟨Dual.embed e,Dual.injective e,?_,?_⟩
  · intro a I _ P hP x hx
    exact keep (LinearMap.mulRight ℚ a) hP x hx
  intro a
  constructor
  · intro h
    apply Dual.forced_scalar e
    intro L x
    have h' := keep L h (ScalarLift.pair x (Dual.embed e a x)) rfl
    exact Eq.symm h'
  rintro ⟨q,rfl⟩
  rw [AlgHom.commutes]
  exact named_rat S q

theorem countable_action [Countable A] :
    ∃ ρ : A →ₐ[ℚ] Module.End ℚ (Space S), Invisible S A ρ :=
  dual_action S A ((power_le_power_left two_ne_zero
    (mk_le_aleph0_iff.mpr (inferInstance : Countable A))).trans_eq two_power_aleph0)

omit [Nontrivial A] in
theorem Invisible.units {ρ : A →ₐ[ℚ] Module.End ℚ (Space S)} (h : Invisible S A ρ)
    (a : Aˣ) {I : Type} [Fintype I] {P : Set (I → Space S)} (hp : (ambient S).alg.has P)
    (v : I → Space S) : ρ a ∘ v ∈ P ↔ v ∈ P := by
  refine ⟨fun hv => ?_,h.2.1 a hp v⟩
  have hh := h.2.1 (↑(a⁻¹)) hp _ hv
  have he : ρ (↑(a⁻¹)) ∘ (ρ a ∘ v) = v := by
    ext i
    change (ρ (↑(a⁻¹)) * ρ a) (v i) = v i
    rw [← map_mul,Units.inv_mul,map_one]
    rfl
  rwa [he] at hh

#print axioms dual_action
#print axioms countable_action
#print axioms Invisible.units

end Graviterra.Hat
