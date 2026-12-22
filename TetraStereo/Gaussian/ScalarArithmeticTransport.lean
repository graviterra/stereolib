import TetraStereo.Gaussian.ScalarArithmeticClosure
import TetraStereo.Gaussian.ScalarRetag

/-!
# Graviterra — arithmetic coordinate changes and quotient tests

A single change sending old predicates of D to old predicates of E
carries the corresponding arithmetic closures the same way. A mark
avoiding every E quotient therefore pulls back to one avoiding every
D quotient.
-/

noncomputable section
namespace Graviterra.ArithmeticClosure

open Function Set Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D E : Old (Space S)} {J : Type} [Fintype J]
  {P : Set (J → Space S)} {T : Space S ≃+ Space S} {X : Space S →+ Space S}

def send (T : Space S ≃+ Space S) (D E : Old (Space S)) : Prop :=
  ∀ {J : Type} [Fintype J] {P : Set (J → Space S)}, D.has P → E.has (Retag.pull T.symm P)

def back (T : Space S ≃+ Space S) (X : Space S →+ Space S) :=
  T.symm.toAddMonoidHom.comp (X.comp T.toAddMonoidHom)

theorem back_apply (T : Space S ≃+ Space S) (X : Space S →+ Space S) (x : Space S) :
    T (back T X x) = X (T x) := T.apply_symm_apply _

theorem back_graph (t : (ambient S).alg.has (ScalarTerms.graph T))
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    (ambient S).alg.has (ScalarTerms.graph (back T X)) := by
  convert Retag.has t hx using 1
  ext v
  change T.symm (X (T (v false))) = v true ↔ X (T (v false)) = T (v true)
  exact T.symm_apply_eq

omit [Fintype J] in
theorem mem {v : J → Space S} :
    T ∘ v ∈ Retag.pull T.symm P ↔ v ∈ P := by
  have e : T.symm ∘ T ∘ v = v := funext fun _ => T.symm_apply_apply _
  exact iff_of_eq (congrArg (· ∈ P) e)

theorem back_preserves (e : send T D E) (k : Preserves E X) : Preserves D (back T X) := by
  intro K _ Q hq v hv
  exact k (e hq) _ (mem.mpr hv)

theorem natural (e : send T D E)
    (t : (ambient S).alg.has (ScalarTerms.graph T))
    (b : (ambient S).alg.has (ScalarTerms.graph T.symm)) :
    send T (hull D) (hull E) := by
  intro K _ Q hq
  refine ⟨Retag.has b hq.1,?_⟩
  intro Y hy k v hv
  have a := hq.2 (back T Y) (back_graph t hy) (back_preserves e k) (T.symm ∘ v) hv
  have y : back T Y ∘ (T.symm ∘ v) = T.symm ∘ (Y ∘ v) :=
    funext fun j => congrArg T.symm (congrArg Y (T.apply_symm_apply _))
  rw [y] at a
  exact a

theorem back_avoids (e : send T D E) (a : Avoids E X) : Avoids D (back T X) := by
  intro I K _ _ Q Z hq hz i o det v hv eq
  refine (mem (T := T)).mp (a (e hq) (e hz) i o ?_ (T ∘ v) (mem.mpr hv) ?_)
  · exact fun w hw hwz => det (T.symm ∘ w) hw hwz
  exact funext fun j => (congrArg T (congrFun eq j)).trans (back_apply T X _)

theorem back_admissible (e : send T D E) (t : (ambient S).alg.has (ScalarTerms.graph T))
    (a : Admissible E X) : Admissible D (back T X) :=
  ⟨back_graph t a.graph,back_preserves e a.keep,back_avoids e a.avoids⟩

#print axioms back_graph
#print axioms back_preserves
#print axioms natural
#print axioms back_avoids
#print axioms back_admissible

end Graviterra.ArithmeticClosure
end
