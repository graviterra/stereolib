import TetraStereo.Gaussian.ScalarAscending
import TetraStereo.Gaussian.ScalarReach

/-!
# Graviterra — the limiting reachable quotient

Both the original relation and every admissible residual have exactly
the same output on the limiting reachable domain. The quotient is an
old label, independent of the candidate operator.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Set Function Filter ScalarTerms ScalarTable Hat
variable {S : Hat.System} {I J : Type} [Fintype I] [Fintype J] {D : Old (Space S)}
  {P : Set (I → Space S)} {Z : Set (J → Space S)}
  {X : Space S →+ Space S} (i o : J → I)
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hp : D.has P)

theorem graph_residual (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    (ambient S).alg.has (plot (residual i o X)) :=
  minus_has (ranks S) (select_has (ambient S).alg o) (map_has hx i)

include hd hp

theorem limit_range {L : (I → Space S) → (J → Space S)}
    (hL : (ambient S).alg.has (plot L)) (hz : D.has Z)
    (conv : Converges S (reach P i o) Z)
    (step : ∀ n, L '' restrictInput P i (reach P i o n) = reach P i o (n+1)) :
    L '' restrictInput P i Z = Z := by
  have named (n) := hd (reach_has i o hp n)
  refine identified (image_has hL (restrict_has i (hd hp) (hd hz))) (hd hz)
    (fun n => named (n+1)) ?_ conv.succ
  intro ε hε
  filter_upwards [conv ε hε] with n hn
  rw [← step n]
  apply (image_dist (ranks S) hL (restrict_has i (hd hp) (hd hz))
    (restrict_has i (hd hp) (named n))).trans_lt
  unfold restrictInput
  rw [inter_comm P,inter_comm P]
  have sel := select_has (ambient S).alg i
  apply (inter_dist (ranks S) (pre_has sel (hd hz)) (pre_has sel (named n)) (hd hp)).trans_lt
  exact (pre_dist (ranks S) sel (hd hz) (named n)).trans_lt hn

include cl

theorem canonical :
    ∃ Z : Set (J → Space S), D.has Z ∧
      (∀ v ∈ P, select i v ∈ Z → select o v ∈ Z) ∧
      ∀ X : Space S →+ Space S, (ambient S).alg.has (ScalarTerms.graph X) →
        Preserves D X → residual i o X '' restrictInput P i Z = Z := by
  obtain ⟨Z,hz,conv⟩ := ascending hd cl (reach_has i o hp) (reach_mono i o
    ((ambient S).zero (hd hp)))
  have r := limit_range i o hd hp (select_has (ambient S).alg o) hz conv (reach_succ _ _ _)
  refine ⟨_,hz,fun v hv h => r.subset ⟨v,⟨hv,h⟩,rfl⟩,?_⟩
  intro X hx keep
  exact limit_range i o hd hp (graph_residual i o hx) hz conv (step_image i o hd hp keep)

#print axioms graph_residual
#print axioms limit_range
#print axioms canonical

end Graviterra.ScalarChain
end
