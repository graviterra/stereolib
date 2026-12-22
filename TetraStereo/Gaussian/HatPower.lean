import TetraStereo.Gaussian.HatPowerModel
import TetraStereo.Gaussian.HatTable

/-!
# Graviterra — exact multiplicity criterion for the arithmetic model

A simultaneous identification with A many copies exists exactly when
A is nonempty and 2 to the power of its cardinality is at most continuum.
This includes all nonempty countable powers without additional set-theoretic
assumptions. No separability of the label family is used.
-/

noncomputable section
namespace Graviterra.Hat

open Function Set Cardinal ScalarTerms
open scoped Cardinal

theorem power_ambient {V K : Type} [AddCommGroup V] [Field K] [Module K V]
    {κ : Cardinal.{0}} {W : ScalarMeets.Space V κ} (H : Ambient W)
    (A : Type) [Nonempty A] (hK : WithLinear H.alg K) (hκ : ℵ₀ < κ)
    (size : #(V ⊕ (A → V)) ≤ κ) :
    ∃ g : V ≃ₗ[K] (A → V), ∀ {I : Type} [Fintype I] {P : Set (I → V)},
      H.alg.has P → ∀ v, v ∈ P ↔ ∀ a, (fun i => g (v i) a) ∈ P := by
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
  obtain ⟨g,hg⟩ := Power.lift A (ScalarPairs.linear D K (lin K h hK)) hκ size
  refine ⟨g,?_⟩
  intro I _ P hp
  let p : ScalarPairs.Pred D I := ⟨fun _ => P,fun [_] => old H.alg F hp⟩
  exact hg p

variable (S : System) (A : Type)

lemma power_card : #(A → Space S) = (2 ^ #A) ^ ℵ₀ := by
  rw [mk_arrow,card_space,lift_id,lift_id,← two_power_aleph0,← Cardinal.power_mul,
    mul_comm, Cardinal.power_mul]

lemma power_bound : #(A → Space S) ≤ 𝔠 ↔ 2 ^ #A ≤ 𝔠 := by
  constructor
  · intro h
    rw [mk_arrow,card_space,lift_id,lift_id] at h
    have h₂ : (2 : Cardinal) ≤ 𝔠 := by simpa using (nat_lt_continuum 2).le
    exact (power_le_power_right h₂).trans h
  intro h
  rw [power_card]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0

variable [Module ℚ (Space S)]

def Copies : Prop :=
  ∃ g : Space S ≃ₗ[ℚ] (A → Space S),
    ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, (ambient S).alg.has P →
      ∀ v, v ∈ P ↔ ∀ a, (fun i => g (v i) a) ∈ P

theorem copies_iff : Copies S A ↔ Nonempty A ∧ 2 ^ #A ≤ 𝔠 := by
  constructor
  · rintro ⟨g,_⟩
    have h : #(A → Space S) = 𝔠 := (mk_congr g.toEquiv).symm.trans (card_space S)
    refine ⟨?_,(power_bound S A).mp h.le⟩
    by_contra hA
    letI := not_nonempty_iff.mp hA
    have h₁ : (1 : Cardinal) < 𝔠 := by simpa using nat_lt_continuum 1
    exact h₁.ne ((mk_eq_one (A → Space S)).symm.trans h)
  rintro ⟨hA,h⟩
  letI := hA
  apply power_ambient (ambient S) A (linear S) aleph0_lt_continuum
  rw [mk_sum,lift_id,lift_id,card_space]
  exact (add_le_add le_rfl ((power_bound S A).mpr h)).trans_eq continuum_add_self

theorem copies_countable [Nonempty A] [Countable A] : Copies S A := by
  rw [copies_iff]
  exact ⟨inferInstance,(power_le_power_left two_ne_zero
    (mk_le_aleph0_iff.mpr (inferInstance : Countable A))).trans_eq two_power_aleph0⟩

/-- The whole operator diagram is transported by one equivalence. -/
theorem copies_graphs (h : Copies S A) :
    ∃ g : Space S ≃ₗ[ℚ] (A → Space S),
      (∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, (ambient S).alg.has P →
        ∀ v, v ∈ P ↔ ∀ a, (fun i => g (v i) a) ∈ P) ∧
      ∀ T : Space S → Space S, (ambient S).alg.has (graph T) →
        ∀ x a, g (T x) a = T (g x a) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,hg,?_⟩
  intro T hT x a
  exact Eq.symm (show T (g x a) = g (T x) a from
    (hg hT (ScalarLift.pair x (T x))).mp rfl a)

#print axioms power_ambient
#print axioms copies_iff
#print axioms copies_countable
#print axioms copies_graphs

end Graviterra.Hat
