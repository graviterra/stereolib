import TetraStereo.Gaussian.ScalarContinuity
import TetraStereo.Gaussian.ScalarDirect

/-!
# Graviterra — the rank closure of an old diagram

We form the actual closure inside the arithmetic labels. It is a diagram,
has the original countable family dense when the finite fragment is
countable, and is preserved by each arithmetic operator preserving the
finite fragment. Arithmetic graph membership matters in the last step.
-/

noncomputable section
namespace Graviterra.ScalarClosed

open Set Function ScalarWitness ScalarMeets ScalarTerms ScalarTable Cardinal
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {P Q : Set (I → V)}

def Approximated (S : Space V κ) (D : Old V) (P : Set (I → V)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q, D.has Q ∧ ScalarTable.dist S P Q < ε

lemma exact_point (S : Space V κ) (h : D.has P) : Approximated S D P :=
  fun _ hε => ⟨P,h,(dist_self S P).trans_lt hε⟩

variable (T : Ranks H) (A : InAmbient H D)

/-- The closure retains only actual distinguished subspaces. -/
def closure (T : Ranks H) (A : InAmbient H D) : Old V where
  has := fun P => H.alg.has P ∧ Approximated S D P
  full := ⟨H.alg.full,exact_point _ D.full⟩
  cap := by
    intro J _ P Q hp hq
    refine ⟨H.alg.cap hp.1 hq.1,?_⟩
    intro ε hε
    obtain ⟨p,hp',dp⟩ := hp.2 _ (half_pos hε)
    obtain ⟨q,hq',dq⟩ := hq.2 _ (half_pos hε)
    exact ⟨p ∩ q,D.cap hp' hq',
      (inter_both T hp.1 hq.1 (A hp') (A hq')).trans_lt (by linarith only [dp,dq])⟩
  sub := by
    intro I J _ _ f P hp
    refine ⟨H.alg.sub f hp.1,?_⟩
    intro ε hε
    obtain ⟨Q,hq,d⟩ := hp.2 ε hε
    exact ⟨_,D.sub f hq,(sub_dist T f hp.1 (A hq)).trans_lt d⟩
  drop := by
    intro I _ P hp
    refine ⟨H.alg.drop hp.1,?_⟩
    intro ε hε
    obtain ⟨Q,hq,d⟩ := hp.2 ε hε
    exact ⟨_,D.drop hq,(drop_dist T hp.1 (A hq)).trans_lt d⟩
  diag := ⟨H.alg.diag,exact_point _ D.diag⟩

theorem inside : InAmbient H (closure T A) := fun {_} [_] {_} h => h.1

lemma into [Fintype I] (h : D.has P) : (closure T A).has P :=
  ⟨A h,exact_point _ h⟩

theorem closed [Fintype I] (hp : H.alg.has P) (h : Approximated S (closure T A) P) :
    (closure T A).has P := by
  refine ⟨hp,?_⟩
  intro ε hε
  obtain ⟨Q,hq,dq⟩ := h _ (half_pos hε)
  obtain ⟨R,hr,dr⟩ := hq.2 _ (half_pos hε)
  exact ⟨R,hr,(triangle T hp hq.1 (A hr)).trans_lt (by linarith only [dq,dr])⟩

theorem dense (small : ∀ (J : Type) [Fintype J], {P : Set (J → V) | D.has P}.Countable) :
    ScalarTable.Dense S (closure T A) := by
  intro n
  let X := {P : Set (Sorts Unit n → V) | D.has P}
  letI : Countable X := (small _).to_subtype
  letI : Nonempty X := ⟨⟨univ,D.full⟩⟩
  obtain ⟨p,hp⟩ := exists_surjective_nat X
  refine ⟨fun i => (p i).val,fun i => into T A (p i).property,?_⟩
  intro P hP ε hε
  obtain ⟨Q,hQ,d⟩ := hP.2 ε hε
  obtain ⟨i,he⟩ := hp ⟨Q,hQ⟩
  exact ⟨i,by change ScalarTable.dist S P (p i).val < ε; rw [he]; exact d⟩

theorem linear (K : Type) [Field K] [Module K V] (l : WithLinear D K) :
    WithLinear (closure T A) K :=
  ⟨fun a => into T A (l.scalar a),into T A l.sum⟩

theorem keeps {X : V →+ V} (hx : H.alg.has (ScalarTerms.graph X))
    (h : Preserves D X) : Preserves (closure T A) X := by
  intro J _ P hp
  let a := act X J
  have ha : H.alg.has (plot a) := act_has hx
  have him := image_has ha hp.1
  have hi := H.alg.cap him hp.1
  have e : a '' P ∩ P = a '' P := by
    apply dist_zero T hi him
    by_contra! pos
    obtain ⟨Q,hq,d⟩ := hp.2 _ (show 0 < ScalarTable.dist S (a '' P ∩ P) (a '' P) / 3 by
      linarith only [pos])
    have him' := image_has ha (A hq)
    have hs : a '' Q ⊆ Q := image_subset_iff.mpr (h hq)
    have h₁ := inter_both T him hp.1 him' (A hq)
    rw [inter_eq_self_of_subset_left hs] at h₁
    have h₂ := triangle T hi him' him
    rw [dist_symm S (a '' Q) (a '' P)] at h₂
    linarith only [d,h₁,h₂,image_dist T ha hp.1 (A hq)]
  intro v hv
  have hmem : a v ∈ a '' P ∩ P := e.symm.subset (mem_image_of_mem a hv)
  exact hmem.2

/-- Preservation of the generating predicates passes to the finite syntax. -/
def invariant (X : V →+ V) : Old V where
  has := fun P => ∀ u ∈ P, X ∘ u ∈ P
  full := fun _ _ => mem_univ _
  cap := by
    intro I _ P Q hp hq v hv
    exact ⟨hp _ hv.1,hq _ hv.2⟩
  sub := by
    intro I J _ _ f P hp u hu
    have eq : plug (X ∘ u) 0 ∘ f = X ∘ (plug u 0 ∘ f) := by
      funext i
      cases hf : f i <;> simp [hf,plug]
    show plug (X ∘ u) 0 ∘ f ∈ P
    rw [eq]
    exact hp _ hu
  drop := by
    intro I _ P hp u hu
    obtain ⟨v,hv⟩ := hu
    have e : plug (X ∘ u) (X v) = X ∘ plug u v := by funext i; cases i <;> rfl
    exact ⟨X v,by rw [e]; exact hp _ hv⟩
  diag := fun _ h => congrArg X h

#print axioms closure
#print axioms closed
#print axioms dense
#print axioms keeps
#print axioms invariant

end Graviterra.ScalarClosed
end
