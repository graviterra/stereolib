import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Nat
import TetraStereo.KernelOnly

/-! # Valence lost at duplicate occurrences in an atomic-number sphere

Each actual occurrence belongs to one parent. At a real occurrence of label
`z`, the retained child list must have length `valence z - 1`. All counts are
of real list entries, including explicit hydrogens and bond copies, without
comparison padding. A terminal duplicate contributes no children. The
assumption on the real child count excludes the distinguished root and
requires any exceptional bond-order or valence convention to be checked.
-/

namespace TetraStereo.Combinatorics.ValenceSphereDeficit

variable {S T Z : Type*}

def deficit (valence : Z → Nat) (label : S → Z) (duplicate : S → Bool) (sphere : List S) : Nat :=
  ((sphere.filter duplicate).map fun s => valence (label s) - 1).sum

/-- Explicit per-occurrence hypotheses for this sphere. -/
def CountsFit (valence : Z → Nat) (label : S → Z) (duplicate : S → Bool)
    (children : S → List T) (sphere : List S) : Prop :=
  ∀ s ∈ sphere, (children s).length = if duplicate s then 0 else valence (label s) - 1

/-- Conservation of outgoing slots before grouping by atomic label. -/
theorem next_add_deficit {v : Z → Nat} {z : S → Z} {dup : S → Bool} {kids : S → List T}
    {sphere : List S} (h : CountsFit v z dup kids sphere) :
    (sphere.flatMap kids).length + deficit v z dup sphere =
      ((sphere.map z).map fun a => v a - 1).sum := by
  induction sphere with
  | nil => rfl
  | cons s ss ih =>
    have head := h s List.mem_cons_self
    have tail := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    unfold deficit at tail ⊢
    rw [List.flatMap_cons, List.length_append, head]
    cases b : dup s <;>
      simp only [List.filter_cons, b, Bool.false_eq_true,
        if_false, if_true, List.map_cons, List.sum_cons] <;> omega

/-- The budget equals the sum over distinct atomic labels of multiplicity
times valence minus one. Subtraction is exact by the conservation theorem. -/
theorem next_eq_histogram_sub_deficit [DecidableEq Z] {v : Z → Nat} {z : S → Z}
    {dup : S → Bool} {kids : S → List T} {sphere : List S} (h : CountsFit v z dup kids sphere) :
    (sphere.flatMap kids).length =
      (∑ a ∈ (sphere.map z).toFinset, (sphere.map z).count a * (v a - 1)) - deficit v z dup sphere := by
  have budget := next_add_deficit h
  rw [Finset.sum_list_map_count] at budget
  simp only [nsmul_eq_mul] at budget
  exact Nat.eq_sub_of_add_eq budget

/-- With equal atomic-label multisets, fewer children is equivalent to a
strictly larger loss of slots at duplicate occurrences. The two spheres may
use different occurrence types, histories and child enumerations. -/
theorem shorter_next_iff {U V : Type*} {v : Z → Nat} {za : S → Z} {zb : T → Z}
    {da : S → Bool} {db : T → Bool} {ka : S → List U} {kb : T → List V}
    {a : List S} {b : List T} (ha : CountsFit v za da ka a) (hb : CountsFit v zb db kb b)
    (same : (a.map za).Perm (b.map zb)) :
    (a.flatMap ka).length < (b.flatMap kb).length ↔ deficit v zb db b < deficit v za da a := by
  have x := next_add_deficit ha
  have y := next_add_deficit hb
  rw [(same.map (fun a => v a - 1)).sum_eq] at x
  omega

/-- One duplicate with at least one otherwise outgoing slot forces a strict
split on the next sphere when the opposite sphere has no duplicates. -/
theorem one_duplicate_forces_split {U V : Type*} {v : Z → Nat} {za : S → Z} {zb : T → Z}
    {da : S → Bool} {db : T → Bool} {ka : S → List U} {kb : T → List V}
    {a : List S} {b : List T} (ha : CountsFit v za da ka a) (hb : CountsFit v zb db kb b)
    (same : (a.map za).Perm (b.map zb)) (x : S) (one : a.filter da = [x])
    (clear : b.filter db = []) (positive : 1 < v (za x)) :
    (a.flatMap ka).length < (b.flatMap kb).length := by
  apply (shorter_next_iff ha hb same).mpr
  simpa [deficit, one, clear] using (Nat.sub_pos_of_lt positive)

assert_kernel_only TetraStereo.Combinatorics.ValenceSphereDeficit.next_add_deficit
assert_kernel_only TetraStereo.Combinatorics.ValenceSphereDeficit.next_eq_histogram_sub_deficit
assert_kernel_only TetraStereo.Combinatorics.ValenceSphereDeficit.shorter_next_iff
assert_kernel_only TetraStereo.Combinatorics.ValenceSphereDeficit.one_duplicate_forces_split

end TetraStereo.Combinatorics.ValenceSphereDeficit
