import Mathlib.Data.List.Permutation

/-! Classification of the descending adjacent-insertion sort used by Centres
on four ligands when each pair has a fixed, strict, antisymmetric comparison.
Parity is measured against the fixed vertex order A,B,C,D. -/
namespace TetraStereo.Combinatorics.TetrahedralPriorityTournament

inductive Vertex where
  | A | B | C | D
  deriving DecidableEq, Repr
open Vertex

/-- One independently chosen winner for each unordered pair.
A true field selects the first of the two vertices in the field name. -/
structure Tournament where
  ab : Bool
  ac : Bool
  ad : Bool
  bc : Bool
  bd : Bool
  cd : Bool
  deriving DecidableEq

def beats (t : Tournament) : Vertex → Vertex → Bool
  | A, B => t.ab  | B, A => !t.ab
  | A, C => t.ac  | C, A => !t.ac
  | A, D => t.ad  | D, A => !t.ad
  | B, C => t.bc  | C, B => !t.bc
  | B, D => t.bd  | D, B => !t.bd
  | C, D => t.cd  | D, C => !t.cd
  | _, _ => false

/-- Reading the six upper-triangle entries recovers any strict tournament. -/
theorem represents (r : Vertex → Vertex → Bool)
    (diag : ∀ x, r x x = false) (opposite : ∀ x y, x ≠ y → r y x = !r x y) :
    ∃ t, ∀ x y, beats t x y = r x y := by
  refine ⟨⟨r A B, r A C, r A D, r B C, r B D, r C D⟩, ?_⟩
  intro x y
  cases x <;> cases y <;> first | rfl | exact (diag _).symm | exact (opposite _ _ (by decide)).symm

def vertices : List Vertex := [A, B, C, D]

def orders := vertices.permutations'

theorem all_input_orders {xs : List Vertex} : xs ∈ orders ↔ xs.Perm vertices :=
  List.mem_permutations'

theorem input_count : orders.length = 24 ∧ orders.Nodup := by decide

/-- The processed prefix is stored in reverse order so insertion tests its last
item first. Move left past each defeated item, stopping at the first winner. -/
def insertRev (t : Tournament) (x : Vertex) : List Vertex → List Vertex
  | [] => [x]
  | h :: rest => if beats t x h then h :: insertRev t x rest else x :: h :: rest

def insertionSort (t : Tournament) (xs : List Vertex) : List Vertex :=
  (xs.foldl (fun rev x => insertRev t x rev) []).reverse

def index : Vertex → Nat
  | A => 0 | B => 1 | C => 2 | D => 3

def inversions : List Vertex → Nat
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (index y < index x)) + inversions xs

def scoreSequence (t : Tournament) : List Nat :=
  let scores := vertices.map fun x => vertices.countP (beats t x)
  [0, 1, 2, 3].flatMap fun n => scores.filter (· == n)

structure SortCounts where
  distinctOutputs : Nat
  evenOutputs : Nat
  oddOutputs : Nat
  deriving DecidableEq

/-- Distinct outputs count distinct linear orders. Even and odd count all
24 input orders with multiplicity, classified by the parity of their output. -/
def sortCounts (t : Tournament) : SortCounts :=
  let ys := orders.map (insertionSort t)
  ⟨ys.eraseDups.length, ys.countP (fun p => inversions p % 2 == 0),
    ys.countP (fun p => inversions p % 2 == 1)⟩

def fixedParity (n : Nat) (c : SortCounts) : Bool :=
  decide (c = ⟨n, 24, 0⟩ ∨ c = ⟨n, 0, 24⟩)

/-- Exhaustive classification of fixed strict pairwise readings. The impossible
fallback excludes every other nondecreasing score sequence. -/
def classified (t : Tournament) : Bool :=
  match scoreSequence t with
  | [0, 1, 2, 3] => fixedParity 1 (sortCounts t)
  | [0, 2, 2, 2] | [1, 1, 1, 3] => fixedParity 3 (sortCounts t)
  | [1, 1, 2, 2] => decide (sortCounts t = ⟨5, 12, 12⟩)
  | _ => false

set_option maxHeartbeats 4000000 in
theorem four_ligand_classification (t : Tournament) : classified t := by
  obtain ⟨a, b, c, d, e, f⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    decide

def tournaments : List Tournament := do
  let bits := [false, true]
  let a ← bits
  let b ← bits
  let c ← bits
  let d ← bits
  let e ← bits
  let f ← bits
  return ⟨a, b, c, d, e, f⟩

theorem orientation_count : tournaments.length = 64 ∧ tournaments.Nodup := by decide

/-- Counts in the order transitive, cyclic with a sink, cyclic with a source,
and strongly connected. In particular, each case of the theorem is inhabited. -/
theorem class_sizes :
    [[0, 1, 2, 3], [0, 2, 2, 2], [1, 1, 1, 3], [1, 1, 2, 2]].map
      (fun s => tournaments.countP (fun t => scoreSequence t == s)) = [24, 8, 8, 24] := by decide

end TetraStereo.Combinatorics.TetrahedralPriorityTournament
