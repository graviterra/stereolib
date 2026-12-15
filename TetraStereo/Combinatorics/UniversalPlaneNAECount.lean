import TetraStereo.Combinatorics.UniversalPlaneNAE
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Satisfying assignments are exactly the labelled proper-motion classes

The NAE reduction preserves the solution count when rigid translations
and proper rotations are ignored. Reflections and permutations of labels
are not quotiented out. The earlier conversion from ordinary disjunctions
can have multiple auxiliary assignments for the same original assignment.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.NAE
open HexagonStrip HexagonCage
noncomputable section
variable {n : ℕ}

abbrev Placements (cs : List (Clause n)) :=
  {p : Label n → V // (frame n).Reads p ∧ Realizes (cs.map request) p}

abbrev Assignments (cs : List (Clause n)) :=
  {s : Fin n → Bool // Satisfies cs s}

abbrev Shapes (cs : List (Clause n)) :=
  Quot (fun p q : Placements cs => Proper p.val q.val)

def assignment (p : Label n → V) : Fin n → Bool := extract ((frame n).signs p)

theorem assignment_invariant {p q : Label n → V} (h : Proper p q) :
    assignment p = assignment q := by
  have volumes := ((sameShape_iff (frame n).a p q).mpr h).2
  funext i
  simp only [assignment,extract,Frame.signs,volumes]

theorem assignment_point (s : Fin n → Bool) : assignment (point (bits s)) = s := by
  funext i
  have vol : volumeAt (frame n).a (point (bits s)) (frame n).b (frame n).c (.inr (i,false)) =
      sign (s i) := by
    have third (x y z : ℝ) : ![x,y,z] (2:Fin 3) = z := rfl
    norm_num [volumeAt,frame,point,X,Y,Z,bits,eval,det,Fin.ext_iff,third]
  rw [assignment,extract,Frame.signs,vol]
  cases s i <;> norm_num [sign]

variable {cs : List (Clause n)}

theorem canonical (p : Placements cs) :
    Proper p.val (point (bits (assignment p.val))) ∧ Satisfies cs (assignment p.val) := by
  have m := ((frame n).normalize_proper (by rw [u_one]; exact one_pos)
    (by rw [w_one]; exact one_pos) p.property.1).2
  rw [pose_eq] at m
  have hit := (proper_realizes m _).mp p.property.2
  have eq := decoded _ hit.1
  rw [eq] at m hit
  exact ⟨m,(encoded_iff cs _).mp hit⟩

theorem same_assignment_iff (p q : Placements cs) :
    assignment p.val = assignment q.val ↔ Proper p.val q.val := by
  refine ⟨fun e => ?_,assignment_invariant⟩
  have first := (canonical p).1
  rw [e] at first
  have a := (sameShape_iff (frame n).a _ _).mpr first
  have b := (sameShape_iff (frame n).a _ _).mpr (canonical q).1
  exact (sameShape_iff (frame n).a _ _).mp
    ⟨fun i j => (a.1 i j).trans (b.1 i j).symm,
     fun i j k => (a.2 i j k).trans (b.2 i j k).symm⟩

def bijection (cs : List (Clause n)) : Shapes cs ≃ Assignments cs where
  toFun := Quot.lift (fun p : Placements cs => ⟨assignment p.val,(canonical p).2⟩)
    (fun _ _ h => Subtype.ext (assignment_invariant h))
  invFun := fun s => Quot.mk _ ⟨point (bits s.val),reads _,(encoded_iff cs _).mpr s.property⟩
  left_inv := fun x => Quot.inductionOn x fun p => by
    apply Eq.symm
    apply Quot.sound
    exact (canonical p).1
  right_inv := fun s => Subtype.ext (assignment_point s.val)

theorem count (cs : List (Clause n)) :
    Nat.card (Shapes cs) = Nat.card (Assignments cs) :=
  Nat.card_congr (bijection cs)

assert_kernel_only assignment_invariant
assert_kernel_only assignment_point
assert_kernel_only canonical
assert_kernel_only same_assignment_iff
assert_kernel_only bijection
assert_kernel_only count

end
end TetraStereo.Combinatorics.UniversalStereo.Plane.NAE
