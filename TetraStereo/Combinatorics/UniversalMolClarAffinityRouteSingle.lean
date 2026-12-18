import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteSelect

/-! # Extracting one admissible continuation from a joint policy -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {T V Z R : Type*} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype Z]
  {pad : Z} {ok : (V → Z → R) → Prop} {L : (T × V → Z) → T × V → Z → R}
  {k : ℕ} {A B : T × V → Bool} {y : T × V → Z} {F G : T × V → Z → R}

theorem single_step (i : T) (pad : Z) (y : T × V → Z)
    (w : (V → Z → R) → (V → Z) → ℝ) (nonnegative : ∀ a b, 0 ≤ w a b)
    (grow : Extends A B) (g : parallel T ok G)
    (keep : ∀ j, A j = true → G j = F j) (finish : k = 0 → B = fun _ => true)
    {H : (T × V → Z) → (V → Z) → V → Z → R}
    (h : ∀ z, Node pad ok (H z) k (lane B i) (lane z i) (lane G i)) :
    ∃ D : (V → Z) → V → Z → R, ∃ f : (V → Z) → ℝ,
      Node pad ok D (k+1) (lane A i) (lane y i) (lane F i) ∧
      subtotal pad (lane A i) (lane y i) w D =
        ∑ t ∈ Batch.segment pad (lane A i) (lane y i), f t ∧
      (∀ t, 0 ≤ f t) ∧
      ∀ z, f (lane z i) ≤ subtotal pad (lane B i) (lane z i) w (H z) := by
  let W z := subtotal pad (lane B i) (lane z i) w (H z)
  choose p q s using select_history i W
  have a : Extends (lane A i) (lane B i) := fun j => grow (i,j)
  have m : ∀ t, Node pad ok (H (p t)) k (lane B i) t (lane G i) := by
    intro t
    have r := h (p t)
    rw [q] at r
    exact r
  have d : k = 0 → lane B i = fun _ => true := fun e => by rw [finish e]; rfl
  refine ⟨_,fun t => subtotal pad (lane B i) t w (H (p t)),
    Node.paste a (g i) (fun j => keep (i,j)) d m,subtotal_step a _ _ w (fun t => H (p t)),
    fun t => sum_nonneg (fun _ _ => nonnegative _ _),?_⟩
  intro z
  have u := s (lane z i) z rfl
  unfold W at u
  rw [q] at u
  exact u

assert_kernel_only single_step

end
end TetraStereo.Clar.Affinity.Route
