import Mathlib.Logic.Equiv.Basic

/-! A return word on the labels need not implement arithmetic inversion.
Injectivity on cut objects suffices to cancel the common return path. -/
namespace Graviterra.HistoryLoops
variable {A L C : Type}

def travel {X : Type} (f : A → X → X) (w : List A) (x : X) : X :=
  w.foldl (fun p a => f a p) x

theorem append {X : Type} (f : A → X → X) (p q : List A) (x : X) :
    travel f (p ++ q) x = travel f q (travel f p x) := by
  simp [travel,List.foldl_append]

theorem cancel (op : A → C → C) (inj : ∀ a, Function.Injective (op a))
    (u : List A) : Function.Injective (travel op u) := by
  induction u with
  | nil => exact fun _ _ e => e
  | cons a u ih => exact ih.comp (inj a)

variable (step : A → L → L) (op : A → C → C) (x : L) (c : C)

/-- One return path per forward path is enough. -/
def Returns : Prop := ∀ p : List A, ∃ u : List A, travel step u (travel step p x) = x

def Fixed : Prop :=
  ∀ p : List A, travel step p x = x → travel op p c = c

theorem same (inj : ∀ a, Function.Injective (op a)) (ret : Returns step x)
    (fix : Fixed step op x c) (p q : List A)
    (eq : travel step p x = travel step q x) :
    travel op p c = travel op q c := by
  obtain ⟨u,hu⟩ := ret p
  apply cancel op inj u
  rw [←append,←append]
  exact (fix _ (by rw [append]; exact hu)).trans
    (fix _ (by rw [append,←eq]; exact hu)).symm

/-- The displayed function is arbitrary outside the orbit.
The cut object C may itself be a family indexed by real thresholds. -/
theorem descent_iff (inj : ∀ a, Function.Injective (op a)) (ret : Returns step x) :
    Fixed step op x c ↔
      ∃ F : L → C, F x = c ∧ ∀ p : List A, F (travel step p x) = travel op p c := by
  classical
  constructor
  · intro fix
    let F (y : L) := if h : ∃ p : List A, travel step p x = y then
                        travel op h.choose c else c
    have spec (p : List A) : F (travel step p x) = travel op p c := by
      have h : ∃ q : List A, travel step q x = travel step p x := ⟨p,rfl⟩
      dsimp only [F]
      rw [dif_pos h]
      exact same step op x c inj ret fix _ _ h.choose_spec
    exact ⟨F,spec [],spec⟩
  · rintro ⟨F,hx,spec⟩ p hp
    rw [←spec,hp,hx]

theorem equivariant (F : L → C)
    (spec : ∀ p : List A, F (travel step p x) = travel op p c) (p q : List A) :
    F (travel step q (travel step p x)) = travel op q (F (travel step p x)) := by
  rw [←append,spec,append,spec]

#print axioms cancel
#print axioms same
#print axioms descent_iff
#print axioms equivariant
end Graviterra.HistoryLoops
