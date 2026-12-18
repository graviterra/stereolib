import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteConserve
import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackFrontier

/-! # Born laws for arbitrarily interleaved copies -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I T Z : Type*} [Fintype I] [Fintype T] [DecidableEq T] [Fintype Z]
  {ok : (Sites I → Z → Bra) → Prop} {k n : ℕ} {v w : Bits I → ℂ}
  {L : (T × Sites I → Z) → T × Sites I → Z → Bra} {r : Bool}

/-- For a complete laboratory transcript, take the product of the Born
weights of the sites belonging to each independent copy. All axes in each
round may depend on prior outcomes from any of the copies. -/
def storedTable (L : (T × Sites I → Z) → T × Sites I → Z → Bra)
    (v : Bits I → ℂ) (y : T × Sites I → Z) :=
  ∏ i, table (lane (L y) i) v (lane y i)

theorem stable_table (v : Bits I → ℂ) (u : ∀ F, ok F → ∀ i, Frame (F i)) :
    Stable ok (fun F => table F v) := by
  intro pad A y F G f g e
  let a : Batch.Plan (Sites I) Z := ⟨pad,A,F,fun _ => G⟩
  have h : a.Valid := ⟨u F f,fun _ => u G g,fun _ => e⟩
  have p (H : Sites I → Z → Bra) (z) : synthesis H id v z = observed H v z :=
    sum_congr rfl fun _ _ => mul_comm _ _
  simp only [table,←p]
  exact h.synthesis_mass y _ _

theorem stored_dist (h : Route.Policy k (parallel T ok) L)
    (u : ∀ F, ok F → ∀ i, Frame (F i)) (hv : Quantum.energy (Quantum.vector v) = 1) :
    Distribution (storedTable L v) := by
  refine ⟨fun _ => prod_nonneg (fun _ _ => Complex.normSq_nonneg _),?_⟩
  exact h.conserved (w := fun _ F => table F v) (fun _ => stable_table v u)
    (fun _ _ f => (table_dist (u _ f) hv).2)

assert_kernel_only stable_table
assert_kernel_only stored_dist

end
end TetraStereo.Clar.Hidden
