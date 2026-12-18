import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackRefine

/-! # Arbitrary single-spin feedback preserves the binary product comparison -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch Feedback
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {r : Bool}
  {y : Sites I → Z} {L : (Sites I → Z) → Sites I → Z → Bra}

theorem Layout.node_simulate (e : Node pad (l.Gapped r) L k A y F) (f : l.Gapped r F) :
    Simulate (Batch.segment pad A y)
      (fun b => pathTable (fun z => gauge (L z)) (l.branch b)) (l.experiment r pad A F y) := by
  induction e with
  | done eq =>
    obtain ⟨H,h,w⟩ := l.experiment_end pad _ f
    refine ⟨fun _ => H,fun _ _ => h,fun b c => ?_⟩
    rw [final_segment,sum_singleton,w]
    simp only [pathTable,eq]
  | step u g w _ _ ih =>
    exact simulation_refine u (l.experiment_step r pad _ f.1 g.1 u w)
      (fun _ h => ih _ h g)

/-- A uniform Blackwell comparison for every number of adaptive rounds, with
arbitrary dependence on the previously measured sites across all hexagons. -/
theorem Layout.policy_compress (e : Route.Policy k (l.Gapped r) L) :
    Garble (pathTable (fun z => gauge (L z)) (l.branch false))
      (pathTable (fun z => gauge (L z)) (l.branch true))
      (fun c : Fin n → Bool => Hidden.trials r false c) (fun c => Hidden.trials r true c) := by
  obtain ⟨pad,F,f,h⟩ := e
  have g := l.node_simulate h f
  rw [root_segment] at g
  obtain ⟨T,t,v⟩ := g
  refine ⟨T,fun z => t z (mem_univ _),fun c => ?_,fun c => ?_⟩
  · exact (l.experiment_start r pad f.1 false c).symm.trans (v false c)
  exact (l.experiment_start r pad f.1 true c).symm.trans (v true c)

assert_kernel_only Layout.node_simulate
assert_kernel_only Layout.policy_compress

end
end TetraStereo.Clar.Hidden
