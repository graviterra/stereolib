import TetraStereo.Combinatorics.UniversalPlaneNAE

/-!
# One fresh literal at every clause position

Indices below n retain the original truth assignment. The three
positions of clause j occupy consecutive indices starting at n+3j.
The new positive literals copy the *evaluated* source literals,
including their polarities. Repeated occurrences remain distinct.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE

variable {n m : ℕ}

def origin (m : ℕ) (l : Literal n) : Literal (n+3*m) := (Fin.castAdd (3*m) l.1,l.2)

def slot (n : ℕ) (j : Fin m) (k : Fin 3) : Literal (n+3*m) :=
  (⟨n+3*j.val+k.val,by omega⟩,false)

def pick (c : Clause n) (k : Fin 3) : Literal n := ![c.1,c.2.1,c.2.2] k

theorem extension (C : Fin m → Clause n) (s : Fin n → Bool) :
    ∃ g : Fin (n+3*m) → Bool, (∀ l, eval g (origin m l) = eval s l) ∧
      ∀ j k, eval g (slot n j k) = eval s (pick (C j) k) := by
  let extra (i : Fin (3*m)) :=
    eval s (pick (C ⟨i.val / 3,by omega⟩) ⟨i.val % 3,by omega⟩)
  refine ⟨Fin.append s extra,fun l => ?_,fun j k => ?_⟩
  · simp [eval,origin]
  let i : Fin (3*m) := ⟨3*j.val + k.val,by omega⟩
  have index : (slot n j k).1 = Fin.natAdd n i := by
    apply Fin.ext
    simp [slot,i,add_assoc]
  change Fin.append s extra (slot n j k).1 = _
  rw [index,Fin.append_right]
  have quotient : (⟨i.val / 3,by omega⟩ : Fin m) = j := Fin.ext (by dsimp [i]; omega)
  have remainder : (⟨i.val % 3,by omega⟩ : Fin 3) = k := Fin.ext (by dsimp [i]; omega)
  unfold extra
  rw [quotient,remainder]

theorem restriction (m : ℕ) (g : Fin (n+3*m) → Bool) :
    ∃ s : Fin n → Bool, ∀ l, eval g (origin m l) = eval s l :=
  ⟨fun i => g (Fin.castAdd (3*m) i),fun _ => rfl⟩

assert_kernel_only extension
assert_kernel_only restriction

end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
