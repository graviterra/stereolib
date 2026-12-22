import TetraStereo.Gaussian.ScalarMetric

/-!
# Graviterra — direct exchange theorem for a separable old diagram

An infinite orbit over a commuting scalar family, with injective
differences and shared comparisons, suffices. The conclusion is a single
rational change of coordinates fixing every old predicate in every arity.
The doubled version is an involution. All rank comparisons of formulas
are conclusions of the theorem.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms ScalarExchange Cardinal
open scoped Cardinal

variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {n : ℕ}

def Dense (S : Space V κ) (D : Old V) : Prop :=
  ∀ n : ℕ, ∃ p : ℕ → Set (Sorts Unit n → V), (∀ i, D.has (p i)) ∧
    ∀ P : Set (Sorts Unit n → V), D.has P → ∀ ε : ℝ, 0 < ε → ∃ i, dist S P (p i) < ε

def pairOp (X Y : V →+ V) : Bool → V → V
  | false => X
  | true => Y

variable (M : Setup H D C q U)

include M in
theorem countable_exceptions (sep : Dense S D) :
    {c | ¬ SameRanks S D (pairOp (U 0) (C c))}.Countable := by
  choose p old near using sep
  let bad (n i : ℕ) := {c | value S (p n i) (U 0) (C c) ≠ value S (p n i) (C c) (U 0)}
  have count (n i) : (bad n i).Countable := one_exceptional M (old n i)
  apply (countable_iUnion (fun n => countable_iUnion (count n))).mono
  intro c hc
  by_contra hbad
  apply hc
  intro n P hp
  change value S P (U 0) (C c) = value S P (C c) (U 0)
  by_contra ne
  let δ := |value S P (U 0) (C c) - value S P (C c) (U 0)|
  have pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨i,hi⟩ := near n P hp (δ/2) (half_pos pos)
  have e : value S (p n i) (U 0) (C c) = value S (p n i) (C c) (U 0) := by
    by_contra no
    exact hbad (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨i,no⟩⟩)
  have hu : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
  have h₁ := lipschitz M.ranks hu (M.ordinary.has c) (M.old hp) (M.old (old n i))
  have h₂ := lipschitz M.ranks (M.ordinary.has c) hu (M.old hp) (M.old (old n i))
  rw [e] at h₁
  rw [abs_sub_comm] at h₂
  have h := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  exact (not_lt_of_ge h) (show dist S P (p n i) + dist S P (p n i) < δ by linarith only [hi])

include M in
lemma facts {c : E} (hc : SameRanks S D (pairOp (U 0) (C c))) :
    Facts H D (pairOp (U 0) (C c)) := by
  refine ⟨M.old,?_,hc⟩
  rintro (_|_)
  · exact M.joint.has (.inr 0)
  exact M.ordinary.has c

variable (K : Type) [Field K] [Module K V]

def Conjugate (D : Old V) (X Y : V →+ V) : Prop :=
  ∃ g : V ≃ₗ[K] V, (∀ x, g (X x) = Y (g x)) ∧ (∀ x, g (Y x) = X (g x)) ∧
    ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P → ∀ v, v ∈ P ↔ g ∘ v ∈ P

def Swap (D : Old V) (X Y : V →+ V) : Prop :=
  ∃ g : (V × V) ≃ₗ[K] (V × V), Involutive g ∧
    (∀ x, g (double X x) = double Y (g x)) ∧
    (∀ x, g (double Y x) = double X (g x)) ∧
    ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P →
      ∀ v, onBoth P v ↔ onBoth P (g ∘ v)

include M in
theorem direct (sep : Dense S D) (lin : WithLinear D K) (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ bad : Set E, bad.Countable ∧ ∀ c ∉ bad,
      Conjugate K D (U 0) (C c) ∧ Swap K D (U 0) (C c) := by
  refine ⟨_,countable_exceptions M sep,?_⟩
  intro c hc
  change ¬¬SameRanks S D (pairOp (U 0) (C c)) at hc
  rw [not_not] at hc
  have h := facts M (c := c) hc
  obtain ⟨g,he,hg,_⟩ := simultaneous K h lin hκ size
  obtain ⟨j,hi,hj,hp⟩ := involution K h lin hκ size
  exact ⟨⟨g,he false,he true,hg⟩,⟨j,hi,hj false,hj true,hp⟩⟩

#print axioms countable_exceptions
#print axioms direct

end Graviterra.ScalarTable
end
