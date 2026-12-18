import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteAdvance

/-! # Adaptive choice of a measurement and of the next set of spins -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {V Z R Y S : Type*} {pad : Z} {ok : (V → Z → R) → Prop}
  {leaf : (V → Z) → V → Z → R} {k : ℕ} {A : V → Bool} {y : V → Z} {F : V → Z → R}

/-- A node certifies the remaining protocol on a history y for which the
set A of already measured sites has rows F. A step chooses the next
cumulative mask B, using a new product of rows G that agrees on A.
Unmeasured rows are placeholders. The history supplied to each child
is the masked vector of all outcomes so far. -/
inductive Node (pad : Z) (ok : (V → Z → R) → Prop)
    (leaf : (V → Z) → V → Z → R) :
    ℕ → (V → Bool) → (V → Z) → (V → Z → R) → Prop
  | done {y F} (e : leaf y = F) :
      Node pad ok leaf 0 (fun _ => true) y F
  | step {k A y F B G} (grow : Extends A B) (good : ok G)
      (keep : ∀ i, A i = true → G i = F i)
      (finish : k = 0 → B = fun _ => true)
      (next : ∀ t, report pad A t = y → Node pad ok leaf k B t G) :
      Node pad ok leaf (k+1) A y F

def Policy (k : ℕ) (ok : (V → Z → R) → Prop) (leaf : (V → Z) → V → Z → R) :=
  ∃ pad F, ok F ∧ Node pad ok leaf k (fun _ => false) (fun _ => pad) F

theorem Node.map (e : Node pad ok leaf k A y F)
    {test : (V → Y → S) → Prop} (coarse : Y → Z) (d : Y) (hd : coarse d = pad)
    (transform : (V → Z → R) → V → Y → S)
    (retain : ∀ G, ok G → test (transform G))
    (locality : ∀ G H i, G i = H i → transform G i = transform H i)
    {x : V → Y} (p : coarse ∘ x = y) :
    Node d test (fun z => transform (leaf (coarse ∘ z))) k A x (transform F) := by
  induction e generalizing x with
  | done t => exact .done (by rw [p,t])
  | @step k A y F B G a g m l _ ih =>
    refine .step a (retain _ g) (fun i b => locality _ _ _ (m i b)) l ?_
    intro t h
    apply ih (coarse ∘ t) _ rfl
    rw [←p,←h]
    funext i
    cases a : A i <;> simp [report,a,hd]

theorem Policy.map (e : Policy k ok leaf) {test : (V → Y → S) → Prop}
    (coarse : Y → Z) (lift : Z → Y) (s : ∀ z, coarse (lift z) = z)
    (transform : (V → Z → R) → V → Y → S)
    (retain : ∀ G, ok G → test (transform G))
    (locality : ∀ G H i, G i = H i → transform G i = transform H i) :
    Policy k test (fun z => transform (leaf (coarse ∘ z))) := by
  obtain ⟨pad,F,g,n⟩ := e
  exact ⟨lift pad,_,retain _ g,n.map coarse _ (s pad) transform retain locality
    (x := fun _ => lift pad) (funext fun _ => s _)⟩

assert_kernel_only Policy.map

end
end TetraStereo.Clar.Affinity.Route
