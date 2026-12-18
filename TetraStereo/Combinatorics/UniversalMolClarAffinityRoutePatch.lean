import TetraStereo.Combinatorics.UniversalMolClarAffinityRoutePolicy

/-! # Pasting local continuations by their current history -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {V Z R : Type*} {pad : Z} {ok : (V → Z → R) → Prop}
  {L M : (V → Z) → V → Z → R} {k : ℕ} {A B : V → Bool} {y : V → Z}
  {F G : V → Z → R}

theorem Node.replace (h : Node pad ok L k A y F)
    (s : ∀ z, report pad A z = y → L z = M z) : Node pad ok M k A y F := by
  induction h with
  | @done t G e =>
    have r : report pad (fun _ => true) t = t := by funext i; simp [report]
    exact .done ((s t r).symm.trans e)
  | step u g w d _ ih =>
    refine .step u g w d (fun t h => ih t h ?_)
    intro z e
    exact s z (by rw [←project u, e,h])

theorem Node.fill (k : ℕ) (pad : Z) (y : V → Z) (f : ok F)
    (s : k = 0 → A = fun _ => true) :
    Node pad ok (fun _ => F) k A y F := by
  induction k generalizing A y with
  | zero => rw [s rfl]; exact .done rfl
  | succ k ih =>
    exact .step (B := fun _ => true) (fun _ _ => rfl) f (fun _ _ => rfl)
      (fun _ => rfl) (fun _ _ => ih _ (fun _ => rfl))

theorem Node.paste (u : Extends A B) (g : ok G) (keep : ∀ i, A i = true → G i = F i)
    (d : k = 0 → B = fun _ => true) {H : (V → Z) → (V → Z) → V → Z → R}
    (next : ∀ t, Node pad ok (H t) k B t G) :
    Node pad ok (fun z => H (report pad B z) z) (k+1) A y F :=
  .step u g keep d fun t _ => (next t).replace (fun z e => by rw [e])

assert_kernel_only Node.replace
assert_kernel_only Node.fill
assert_kernel_only Node.paste

end
end TetraStereo.Clar.Affinity.Route
