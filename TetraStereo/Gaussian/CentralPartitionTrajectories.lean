import TetraStereo.Gaussian.CentralPartitionReach
import TetraStereo.Gaussian.ScalarLocalTest
import TetraStereo.Gaussian.ScalarColumnDistribution

/-!
# Graviterra — one vector and an invariant quotient suffice

The trajectories of a maximizing invariant relation are predictable in
a common invariant quotient. The rank still visible after passage to
that quotient is at least the cumulative degree mass through n+1.
The proof uses no unary splitting or scalar-coincidence hypothesis.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarTable ScalarChain ScalarIteration ColumnInvariant
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {I J : Type} [Fintype I] [Fintype J] {P : Set (I → Space S)} {Z : Set (J → Space S)}
  (i o : J → I) (hd : InAmbient (ambient S) D)
  (hx : (ambient S).alg.has (ScalarTerms.graph X))
include hd hx

theorem reachable_bound (hp : D.has P) (hz : D.has Z)
    (e : ScalarTable.residual i o X '' restrictInput P i Z = Z) :
    rank (part (ScalarTable.residual i o X) (restrictInput P i Z)) ≤ rank (part (select i) P) := by
  have hw := hd (restrict_has i hp hz)
  have a := select_has (ambient S).alg i
  have b : rank (select i '' restrictInput P i Z) ≤ rank Z :=
    mono (ranks S) (image_has a hw) (hd hz) (image_subset_iff.mpr (fun _ h => h.2))
  have k : rank (part (select i) (restrictInput P i Z)) ≤ rank (part (select i) P) :=
    mono (ranks S) (part_has a hw) (part_has a (hd hp)) (fun _ h => ⟨h.1.1,h.2⟩)
  have u : rank (restrictInput P i Z) =
      rank (select i '' restrictInput P i Z) + rank (part (select i) (restrictInput P i Z)) :=
    nullity (ranks S) a hw
  have v : rank (restrictInput P i Z) = rank Z +
      rank (part (ScalarTable.residual i o X) (restrictInput P i Z)) := by
    conv_rhs => lhs; rw [← e]
    exact nullity (ranks S) (graph_residual i o hx) hw
  exact le_of_add_le_add_left (v.symm.trans_le (u.trans_le (add_le_add b k)))

variable [Module ℚ (Space S)] (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ) (keep : Preserves D X)
include cl lin keep

omit [Fintype I] [Fintype J] in
theorem invariant_maximum (n : ℕ) :
    ∃ P : Set (Index n Unit → Space S), D.has P ∧ Invariant D P ∧
      gain X P = potential D X n := by
  obtain ⟨P,hp,b,_,k⟩ := ColumnMinimum.worst hd cl lin hx n Unit
  have inv : Invariant D P := fun T ht => k T ht (ColumnMinimum.commute keep ht)
  refine ⟨P,hp,inv,le_antisymm (le_potential hd cl lin hx hp) ?_⟩
  obtain ⟨Q,hq,e,_⟩ := maximizer hd cl lin hx n
  rw [← e]
  simpa only [ColumnMinimum.cost,neg_sub,gain] using neg_le_neg (b Q hq)

omit [Fintype I] [Fintype J] in
theorem trajectory_rank (n : ℕ) :
    ∃ (P : Set (Index (n+1) Unit → Space S)) (Z : Set (Index n Unit → Space S)),
      D.has P ∧ Invariant D P ∧ gain X P = potential D X (n+1) ∧
      D.has Z ∧ Invariant D Z ∧
      (∀ v ∈ list X P, ScalarLocal.Predicts D Z (select prev v) X) ∧
      (distribution hd cl lin hx keep).cdf n ≤
        rank (list X P) - rank (list X (restrictInput P prev Z)) := by
  obtain ⟨P,hp,inv,e⟩ := invariant_maximum hd hx cl lin keep (n+1)
  obtain ⟨Z,hz,fix,det,onto⟩ := reachable prev next hd cl hp inv
  refine ⟨P,Z,hp,inv,e,hz,fix,?_,?_⟩
  · exact fun _ hv => ScalarLocal.of_old_relation hp prev next det hv.1
      (funext ((res_zero _ _ _ _).mp hv.2))
  rw [← DegreeLaw.step,representation]
  exact (upper_slope hd cl lin hx hp e).trans
    (sub_le_sub_left (reachable_bound prev next hd hx hp hz (onto X hx keep)) _)

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.reachable_bound
#print axioms Graviterra.CentralPartition.invariant_maximum
#print axioms Graviterra.CentralPartition.trajectory_rank
