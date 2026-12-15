import TetraStereo.Combinatorics.UniversalOrbitGeometrySignMatrix
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cutting the marked sign graph

The two inputs have the full length, but only the selected coordinates
of the first and the unselected coordinates of the second participate.
The graph may be directed. Either polarity of an active arc propagates
agreement of solutions in both directions.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
open Relation
variable {n : ℕ}

def splice (L x y : Fin n → Bool) := fun i => if L i then x i else y i

def apart (E : Edges n) (L x y : Fin n → Bool) := good E (splice L x y)

def rowSupport (E : Edges n) (L : Fin n → Bool) :=
  {s : Set (Fin n → Bool) | s.Nonempty ∧ ∃ x, s = {y | apart E L x y}}

def active (E : Edges n) (i j : Fin n) := (E i j).1 = true ∨ (E i j).2 = true

abbrev Component (E : Edges n) := Quotient (EqvGen.setoid (active E))

def component (E : Edges n) (i : Fin n) : Component E := Quotient.mk _ i

def crossed (E : Edges n) (L : Fin n → Bool) :=
  {c : Component E | (∃ i, component E i = c ∧ L i = true) ∧
    (∃ j, component E j = c ∧ L j = false)}

theorem component_eq {E : Edges n} {i j : Fin n} :
    component E i = component E j ↔ EqvGen (active E) i j :=
  ⟨Quotient.exact,Quotient.sound (s := EqvGen.setoid (active E)) (a := i) (b := j)⟩

private theorem lock {p : Flags} {a b c d : Bool} (h : permitted p a b) (k : permitted p c d)
    (e : p.1 = true ∨ p.2 = true) : a = c ↔ b = d := by
  rcases e with e|e
  · rw [h.1 e,k.1 e]
  have s := h.2 e
  have t := k.2 e
  clear h k e
  revert s t
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem good.agree {E : Edges n} {x y : Fin n → Bool} (hx : good E x) (hy : good E y)
    {i j : Fin n} (e : component E i = component E j) : x i = y i ↔ x j = y j := by
  rw [component_eq] at e
  induction e with
  | rel u v a => exact lock (hx u v) (hy u v) a
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

theorem good.flip {E : Edges n} {x : Fin n → Bool} (hx : good E x)
    (keep : Component E → Bool) :
    good E (fun i => if keep (component E i) then x i else !x i) := by
  intro i j
  by_cases h : active E i j
  · have e := component_eq.mpr (EqvGen.rel i j h)
    simp only [e]
    cases keep (component E j)
    · simpa [permitted] using hx i j
    exact hx i j
  exact ⟨fun a => (h (.inl a)).elim,fun a => (h (.inr a)).elim⟩

private theorem permitted_rect {p : Flags} {a a' b b' : Bool}
    (h : permitted p a b) (k : permitted p a' b) (l : permitted p a' b') :
    permitted p a b' := by
  by_cases e : p.1 = true ∨ p.2 = true
  · rw [(lock h k e).mpr rfl]
    exact l
  exact ⟨fun a => (e (.inl a)).elim,fun a => (e (.inr a)).elim⟩

theorem apart_rect (E : Edges n) (L x x' y y' : Fin n → Bool)
    (a : apart E L x y) (b : apart E L x' y) (c : apart E L x' y') :
    apart E L x y' := by
  intro i j
  have u := a i j
  have v := b i j
  have w := c i j
  cases hi : L i <;> cases hj : L j <;> simp only [splice,hi,hj,Bool.false_eq_true,if_false,
    if_true] at u v w ⊢
  · exact w
  · exact permitted_rect w v u
  · exact permitted_rect u v w
  exact u

theorem splice_self (L x : Fin n → Bool) : splice L x x = x := by
  funext i
  simp [splice]

theorem apart_self (E : Edges n) (L x : Fin n → Bool) : apart E L x x ↔ good E x := by
  rw [apart,splice_self]

theorem rowSupport_empty (E : Edges n) (L : Fin n → Bool) (h : ¬ ∃ d, good E d) :
    rowSupport E L = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨⟨y,hy⟩,x,rfl⟩
  exact h ⟨splice L x y,hy⟩

assert_kernel_only component_eq
assert_kernel_only good.agree
assert_kernel_only good.flip
assert_kernel_only apart_rect
assert_kernel_only splice_self
assert_kernel_only apart_self
assert_kernel_only rowSupport_empty
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
