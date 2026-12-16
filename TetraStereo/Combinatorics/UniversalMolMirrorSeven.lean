import TetraStereo.KernelOnly
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Two seven-sheet assignments to the three paths of a theta graph

Use the cyclic Fano plane with lines x + {0, 1, 3}. The two actions
on points and lines have identical counts on every word but a
different answer to a joint return query.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

abbrev Sheet := Fin 7

inductive Gate
  | plain | spin | flip
  deriving DecidableEq, Fintype

def turn (dual : Bool) : Sheet → Sheet :=
  if dual then ![0,4,2,3,1,6,5] else ![1,0,5,3,4,2,6]

private theorem twice (dual : Bool) : ∀ i, turn dual (turn dual i) = i := by
  cases dual <;> decide +kernel

def route (dual : Bool) : Gate → Equiv.Perm Sheet
  | .plain => Equiv.refl _
  | .spin => ⟨fun i => i+1,fun i => i-1,by decide +kernel,by decide +kernel⟩
  | .flip => ⟨turn dual,turn dual,twice dual,twice dual⟩

def incident (i l : Sheet) : ℕ :=
  if i = l ∨ i = l+1 ∨ i = l+3 then 1 else 0

def Compatible (p q : Equiv.Perm Sheet) :=
  ∀ i l, incident (p i) (q l) = incident i l

theorem preserves (g : Gate) : Compatible (route false g) (route true g) := by
  unfold Compatible
  cases g <;> decide +kernel

assert_kernel_only preserves
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

