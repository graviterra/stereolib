import TetraStereo.Combinatorics.UniversalMolClarAffinityRoutePolicy

/-! # Normalization for a tree with a history-dependent choice of sites -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {V Z K : Type*} [Fintype V] [DecidableEq V] [Fintype Z] [Fintype K]
  {pad : Z} {ok : (V → Z → Bra) → Prop} {leaf : (V → Z) → V → Z → Bra}
  {k : ℕ} {A : V → Bool} {y : V → Z} {F : V → Z → Bra}

theorem Node.mass (e : Node pad ok leaf k A y F) (base : ok F)
    (unit : ∀ G, ok G → ∀ i, Frame (G i)) (p : K → V → Bool) (a : K → ℂ) :
    (∑ z ∈ Batch.segment pad A y, Complex.normSq (synthesis (leaf z) p a z)) =
      ∑ z ∈ Batch.segment pad A y, Complex.normSq (synthesis F p a z) := by
  induction e with
  | done e => rw [final_segment,sum_singleton,sum_singleton,e]
  | @step k A y F B G b g keep _ _ ih =>
    let r : Batch.Plan V Z := ⟨pad,A,F,fun _ => G⟩
    have h : r.Valid := ⟨unit F base,fun _ => unit G g,fun _ => keep⟩
    apply Eq.trans _ (h.synthesis_mass y p a)
    change _ = ∑ z ∈ Batch.segment pad A y, Complex.normSq (synthesis G p a z)
    rw [segment_refine b,segment_refine b pad y (fun z => Complex.normSq (synthesis G p a z))]
    exact sum_congr rfl fun t m => ih t (mem_filter.mp m).2 g

theorem Policy.mass (e : Policy k ok leaf)
    (unit : ∀ G, ok G → ∀ i, Frame (G i)) (p : K → V → Bool) (a : K → ℂ) :
    ∃ F : V → Z → Bra, (∀ i, Frame (F i)) ∧
      (∑ z, Complex.normSq (synthesis (leaf z) p a z)) =
        ∑ z, Complex.normSq (synthesis F p a z) := by
  obtain ⟨pad,F,g,h⟩ := e
  exact ⟨F,unit F g,by simpa only [root_segment] using h.mass g unit p a⟩

assert_kernel_only Node.mass
assert_kernel_only Policy.mass

end
end TetraStereo.Clar.Affinity.Route
