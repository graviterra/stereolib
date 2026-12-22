import TetraStereo.Gaussian.ScalarReachLimit
import TetraStereo.Gaussian.ScalarQuotientTest
import TetraStereo.Gaussian.ScalarGeneric

/-!
# Graviterra — absence of quotient coincidences determines every test rank

One old quotient supplies the exact kernel rank of the entire pencil.
A projection of that kernel uses a second old domain, so the same test
determines every finite response with hidden witnesses.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Set Function ScalarTerms ScalarTable Hat
variable {S : Hat.System} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {D : Old (Space S)} {P : Set (I → Space S)}
  {X Y : Space S →+ Space S} (i o : J → I) (k : K → I)
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)

structure Admissible (D : Old (Space S)) (X : Space S →+ Space S) : Prop where
  graph : (ambient S).alg.has (ScalarTerms.graph X)
  keep : Preserves D X
  avoids : Avoids D X

include hd cl

theorem kernel_formula (hp : D.has P) :
    ∃ Z : Set (J → Space S), D.has Z ∧
      ∀ X : Space S →+ Space S, Admissible D X →
        rank (part (residual i o X) P) = rank (restrictInput P i Z) - rank Z := by
  obtain ⟨Z,hz,det,onto⟩ := canonical i o hd cl hp
  refine ⟨_,hz,?_⟩
  intro X a
  have eq : part (residual i o X) (restrictInput P i Z) = part (residual i o X) P := by
    ext v
    refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
    intro h
    refine ⟨⟨h.1,a.avoids hp hz i o det v h.1 ?_⟩,h.2⟩
    exact funext ((res_zero _ _ _ _).mp h.2)
  have e := nullity (ranks S) (graph_residual i o a.graph) (hd (restrict_has i hp hz))
  rw [eq,onto X a.graph a.keep] at e
  exact eq_sub_of_add_eq' e.symm

variable (a : Admissible D X) (b : Admissible D Y)
include a b

theorem kernel_eq (hp : D.has P) :
    rank (part (residual i o X) P) = rank (part (residual i o Y) P) := by
  obtain ⟨_,_,h⟩ := kernel_formula i o hd cl hp
  exact (h X a).trans (h Y b).symm

theorem score_eq (hp : D.has P) :
    score (ranked S) P i o k X = score (ranked S) P i o k Y := by
  have hq : D.has (part (select k) P) :=
    D.cap hp (ScalarMatrixRules.map_preimage (select_has D k) (bot_has D))
  have he (T : Space S →+ Space S) (ht : (ambient S).alg.has (ScalarTerms.graph T)) :
      rank (part (residual i o T) P) = score (ranked S) P i o k T +
      rank (part (residual i o T) (part (select k) P)) := by
    have e : part (select k) (part (residual i o T) P) =
        part (residual i o T) (part (select k) P) := by ext; exact and_right_comm
    have n := nullity (ranks S) (select_has (ambient S).alg k)
      (part_has (graph_residual i o ht) (hd hp))
    rw [e] at n
    exact n
  have h : _ := he X a.graph
  rw [kernel_eq i o hd cl a b hp,kernel_eq i o hd cl a b hq,he Y b.graph] at h
  exact add_right_cancel h.symm

theorem agrees : Agrees (ranked S) D X Y :=
  fun {_ _ _} [_] [_] [_] {_} hp i o k => score_eq i o k hd cl a b hp

#print axioms kernel_formula
#print axioms kernel_eq
#print axioms score_eq
#print axioms agrees

end Graviterra.ScalarChain
end
