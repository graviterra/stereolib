import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteEnds

/-! # An exponential affinity loss under three fully adaptive rounds -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {h : Fin n → List Mask}
  {y : Sites I → Z} {L : (Sites I → Z) → Sites I → Z → Bra}

theorem Layout.node_affinity (e : Node pad l.Permitted L k A y F) (f : l.Permitted F)
    (p : l.Paths A k h) :
    (∑ z ∈ Batch.segment pad A y,
      ‖observed (gauge (L z)) (l.branch false) z‖ *
        ‖observed (gauge (L z)) (l.branch true) z‖) ≤ l.capital pad h A F y := by
  induction e generalizing h with
  | done eq =>
    rw [final_segment,sum_singleton,eq]
    exact l.capital_end pad _ f p
  | @step k A y F B G u g w q _ ih =>
    rw [segment_refine u]
    apply le_trans _ (l.capital_step pad y f g p u w q)
    exact sum_le_sum fun t r => ih t (mem_filter.mp r).2 g (l.next_paths p u)

theorem Layout.policy_affinity (e : Policy 3 l.Permitted L) :
    (∑ z, ‖observed (gauge (L z)) (l.branch false) z‖ *
      ‖observed (gauge (L z)) (l.branch true) z‖) ≤ Route.bound ^ n := by
  obtain ⟨pad,F,f,r⟩ := e
  have t := (l.node_affinity r f l.empty_paths).trans (l.capital_start pad f)
  rwa [root_segment] at t

def pathTable (L : (Sites I → Z) → Sites I → Z → Bra) (v : Bits I → ℂ) (z : Sites I → Z) :=
  table (L z) v z

theorem Layout.policy_variation (e : Policy 3 l.Permitted L) :
    variation (pathTable (fun z => gauge (L z)) (l.cat false))
      (pathTable (fun z => gauge (L z)) (l.cat true)) ≤ Route.bound ^ n :=
  (sum_le_sum fun z _ => l.bound z).trans (l.policy_affinity e)

theorem path_dist {ok : (Sites I → Z → Bra) → Prop} (e : Policy k ok L)
    (unit : ∀ G, ok G → ∀ i, Frame (G i)) {v : Bits I → ℂ}
    (p : Quantum.energy (Quantum.vector v) = 1) : Distribution (pathTable L v) := by
  refine ⟨fun _ => Complex.normSq_nonneg _,?_⟩
  obtain ⟨F,f,r⟩ := e.mass unit id v
  have a (G : Sites I → Z → Bra) (z) :
      synthesis G id v z = observed G v z :=
    sum_congr rfl fun _ _ => mul_comm _ _
  refine Eq.trans ?_ (table_dist f p).2
  simpa only [a] using r

assert_kernel_only Layout.policy_affinity
assert_kernel_only Layout.policy_variation
assert_kernel_only path_dist

end
end TetraStereo.Clar.Hidden
