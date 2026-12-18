import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteLanes

/-! # Optimal selection among the finitely many continuations actually offered -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {T V Z R : Type*} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype Z]
  {pad : Z} {ok : (V → Z → R) → Prop} {L : (T × V → Z) → T × V → Z → R}
  {k : ℕ} {A B : T × V → Bool} {y : T × V → Z} {F G : T × V → Z → R}

/-- A nonnegative payoff can be optimized against a finite set of other
histories with the same local report. There is no compactness assumption
on the action space. -/
theorem select_history (i : T) (w : (T × V → Z) → ℝ) (t : V → Z) :
    ∃ y : T × V → Z, lane y i = t ∧ ∀ z, lane z i = t → w y ≤ w z := by
  let E := univ.filter fun z : T × V → Z => lane z i = t
  have e : E.Nonempty :=
    ⟨fun x => t x.2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨y,h,u⟩ := E.exists_min_image w e
  exact ⟨y,(mem_filter.mp h).2,fun z d => u z (mem_filter.mpr ⟨mem_univ _,d⟩)⟩

def subtotal (pad : Z) (A : V → Bool) (y : V → Z)
    (w : (V → Z → R) → (V → Z) → ℝ) (H : (V → Z) → V → Z → R) :=
  ∑ z ∈ Batch.segment pad A y, w (H z) z

theorem subtotal_step {A B : V → Bool} (u : Extends A B) (pad : Z) (y : V → Z)
    (w : (V → Z → R) → (V → Z) → ℝ) (H : (V → Z) → (V → Z) → V → Z → R) :
    subtotal pad A y w (fun z => H (report pad B z) z) =
      ∑ t ∈ Batch.segment pad A y, subtotal pad B t w (H t) := by
  unfold subtotal
  rw [segment_refine u]
  refine sum_congr rfl fun t _ => sum_congr rfl fun z hz => ?_
  dsimp only
  rw [show report pad B z = t from (mem_filter.mp hz).2]

assert_kernel_only select_history
assert_kernel_only subtotal_step

end
end TetraStereo.Clar.Affinity.Route
