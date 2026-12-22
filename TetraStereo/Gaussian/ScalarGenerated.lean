import TetraStereo.Gaussian.ScalarClosed
import Mathlib.Algebra.Module.Rat

/-!
# Graviterra — generating a closed rational diagram

Adjoin addition and all rational scalars, take the finite relational
operations, then close in rank. This is the least such diagram. Keeping a
countable collection of generators suffices to keep the whole diagram
for any operator with an arithmetic graph.
-/

noncomputable section
namespace Graviterra.ScalarGenerated

open Set Function ScalarWitness ScalarMeets ScalarTerms ScalarTable ScalarSyntax Cardinal
variable {V : Type} [AddCommGroup V] [Module ℚ V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V}

variable (L : ListOf V)

def sorts : L.index ⊕ Option ℚ → Type
  | .inl a => L.sort a
  | .inr none => Option Bool
  | .inr (some _) => Bool

def expanded : ListOf V where
  index := L.index ⊕ Option ℚ
  sort := sorts L
  fin := by
    rintro (a|(_|q))
    · exact L.fin a
    · exact inferInstanceAs (Fintype (Option Bool))
    exact inferInstanceAs (Fintype Bool)
  pred := by
    rintro (a|(_|q))
    · exact L.pred a
    · exact {u : Option Bool → V | u (some false) + u (some true) = u none}
    exact ScalarTerms.graph (fun x : V => q • x)

lemma accepts (h : ∀ a, D.has (L.pred a)) (lin : WithLinear D ℚ) :
    ∀ a, D.has ((expanded L).pred a) := by
  rintro (a|(_|q))
  · exact h a
  · exact lin.sum
  exact lin.scalar q

lemma diagonal : {u : Bool → V | u false = u true} ∈ ScalarSyntax.finite (expanded L) Bool := by
  have hp : ScalarTerms.graph (fun x : V => (1 : ℚ) • x) ∈
      ScalarSyntax.finite (expanded L) Bool := pred_mem (expanded L) (.inr (some 1))
  simpa only [ScalarTerms.graph,one_smul] using hp

def fragment : Old V := diagram (expanded L) (diagonal L)

lemma basic (a : L.index) : (fragment L).has (L.pred a) :=
  pred_mem (expanded L) (.inl a)

theorem laws : WithLinear (fragment L) ℚ :=
  ⟨fun q => pred_mem (expanded L) (.inr (some q)),pred_mem (expanded L) (.inr none)⟩

structure Source (H : Ambient S) (L : ListOf V) : Prop where
  ranks : Ranks H
  linear : WithLinear H.alg ℚ
  entries : ∀ a, H.alg.has (L.pred a)

variable {L} (A : Source H L)

include A in
theorem inside : InAmbient H (fragment L) := by
  intro I _ P hp
  exact generated (expanded L) _ (accepts L A.entries A.linear) hp

def complete : Old V := ScalarClosed.closure A.ranks (inside A)

theorem incl : InAmbient H (complete A) := ScalarClosed.inside A.ranks (inside A)

theorem lin : WithLinear (complete A) ℚ :=
  ScalarClosed.linear _ _ _ (laws L)

theorem entry (a : L.index) : (complete A).has (L.pred a) :=
  ScalarClosed.into _ _ (basic L a)

theorem dense : ScalarTable.Dense S (complete A) :=
  ScalarClosed.dense _ _ (finite_countable (expanded L))

variable {I : Type} [Fintype I] {P : Set (I → V)}

theorem closed (h : H.alg.has P) (hP : ScalarClosed.Approximated S (complete A) P) :
    (complete A).has P := ScalarClosed.closed _ _ h hP

def Closed (H : Ambient S) (D : Old V) : Prop :=
  ∀ {J : Type} [Fintype J] {Q : Set (J → V)}, H.alg.has Q →
    ScalarClosed.Approximated S D Q → D.has Q

theorem least (cl : Closed H D) (l : WithLinear D ℚ) (en : ∀ a, D.has (L.pred a))
    (h : (complete A).has P) : D.has P := by
  apply cl h.1
  intro ε hε
  obtain ⟨Q,hq,d⟩ := h.2 ε hε
  exact ⟨Q,generated _ D (accepts L en l) hq,d⟩

theorem keeps {X : V →+ V} (hx : H.alg.has (ScalarTerms.graph X))
    (h : ∀ a, ∀ v ∈ L.pred a, X ∘ v ∈ L.pred a) : Preserves (complete A) X := by
  have hl : WithLinear (ScalarClosed.invariant X) ℚ := by
    constructor
    · intro q v hv
      exact (map_rat_smul X q (v false)).symm.trans (congrArg X hv)
    intro v hv
    exact (map_add X _ _).symm.trans (congrArg X hv)
  apply ScalarClosed.keeps _ _ hx
  intro J _ Q hq
  exact generated _ _ (accepts L h hl) hq

#print axioms laws
#print axioms complete
#print axioms dense
#print axioms least
#print axioms keeps

end Graviterra.ScalarGenerated
end
