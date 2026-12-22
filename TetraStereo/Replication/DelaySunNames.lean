import TetraStereo.Replication.DelaySunGraph

/-!
# Ordering the central triangle of the 3-sun

A relation covering the edges with no directed triangle admits an
ordered naming of the three central vertices. Each attached leaf is
then named by the pair of central vertices it sees.
-/
namespace Replication.GraphMargin.DelaySun

theorem names (R : Fin 6 → Fin 6 → Prop)
    (hR : ∀ i j, graph.q i j = 2 → R i j ∨ R j i)
    (cycle : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → R i j → R j k → R k i → False) :
    ∃ a b c u v w : Fin 6, R a b ∧ R a c ∧ R b c ∧
      graph.q a u = 2 ∧ graph.q b u = 2 ∧ graph.q a v = 2 ∧ graph.q c v = 2 ∧
      graph.q b w = 2 ∧ graph.q c w = 2 ∧ graph.q a b = 2 ∧
      ({a,b,c,u,v,w} : Finset (Fin 6)).card = 6 ∧
      (∀ f : Fin 6 → ℕ, ∑ i, f i = f a + f b + f c + f u + f v + f w) := by
  rcases hR 2 3 rfl with h23 | h32 <;>
    rcases hR 2 4 rfl with h24 | h42 <;>
    rcases hR 3 4 rfl with h34 | h43
  · refine ⟨2,3,4,0,1,5,h23,h24,h34,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl
  · refine ⟨2,4,3,1,0,5,h24,h23,h43,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl
  · exact (cycle 2 3 4 (by decide) (by decide) (by decide) h23 h34 h42).elim
  · refine ⟨4,2,3,1,5,0,h42,h43,h23,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl
  · refine ⟨3,2,4,0,5,1,h32,h34,h24,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl
  · exact (cycle 3 2 4 (by decide) (by decide) (by decide) h32 h24 h43).elim
  · refine ⟨3,4,2,5,0,1,h34,h32,h42,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl
  · refine ⟨4,3,2,5,1,0,h43,h42,h32,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl

#print axioms names
end Replication.GraphMargin.DelaySun
