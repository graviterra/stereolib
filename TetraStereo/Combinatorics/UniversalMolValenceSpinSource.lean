import Mathlib.Data.List.Sort
import TetraStereo.Combinatorics.UniversalMolValenceRing
import TetraStereo.Combinatorics.UniversalMolResonanceReadHull

/-!
# From the two parsed six-ring placements to the singlet test

Right vertex i has source index 2i+1. Its left partner P i has index
2(P i). Both endpoints use the parser's unoriented edge convention.
No ordering of the edges is assumed when identifying permutations.

The source supplies the graph and formal placements. Assigning a
product of oriented singlets to each placement, choosing the equal
positive sum, and choosing the spin observable are additional model
assumptions. This gives no experimental prediction on its own.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.SpinSource

open Equiv Resonance Resonance.Spin
variable {n : ℕ}

def pair (i j : Fin n) : ℕ × ℕ :=
  (min (2*i.val+1) (2*j.val), max (2*i.val+1) (2*j.val))

def pairs (P : Perm (Fin n)) :=
  (List.finRange n).map fun i => pair i (P i)

theorem pair_eq {i j k l : Fin n} (e : pair i j = pair k l) : i = k ∧ j = l := by
  simp only [pair, Prod.mk.injEq, min_def, max_def] at e
  split_ifs at e <;> omega

theorem unique {P Q : Perm (Fin n)} (h : (pairs P).Perm (pairs Q)) : P = Q := by
  apply Equiv.ext
  intro i
  have mem : pair i (P i) ∈ pairs Q :=
    h.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  obtain ⟨j,_,hj⟩ := List.mem_map.mp mem
  obtain ⟨rfl,e⟩ := pair_eq hj
  exact e.symm

def Matches (src : String) (P : Perm (Fin n)) : Prop :=
  ∃ ds ∈ Lewis.placements src, ds.Perm (pairs P)

def right (e : ℕ × ℕ) := if e.1 % 2 = 1 then e.1 else e.2

def byRight (ds : List (ℕ × ℕ)) :=
  ds.insertionSort fun a b => right a ≤ right b

def Two (src : String) : Prop :=
  (Lewis.placements src).map byRight = [pairs (finRotate 3),pairs (1 : Perm (Fin 3))] ∨
  (Lewis.placements src).map byRight = [pairs (1 : Perm (Fin 3)),pairs (finRotate 3)]

set_option maxHeartbeats 4500000 in
theorem benzene : Two "c1ccccc1" := by unfold Two; decide +kernel

set_option maxHeartbeats 4500000 in
theorem pyridine : Two "n1ccccc1" := by unfold Two; decide +kernel

variable {src : String}

theorem matches_iff (h : Two src) (P : Perm (Fin 3)) :
    Matches src P ↔ P = 1 ∨ P = finRotate 3 := by
  have table (ds : List (ℕ × ℕ)) :
      ds ∈ (Lewis.placements src).map byRight ↔
        ds = pairs (1 : Perm (Fin 3)) ∨ ds = pairs (finRotate 3) := by
    rcases h with e|e <;> simp [e, or_comm]
  constructor
  · rintro ⟨ds,mem,eq⟩
    have e : (byRight ds).Perm (pairs P) := (List.perm_insertionSort (fun a b => right a ≤ right b) ds).trans eq
    rcases (table _).mp (List.mem_map_of_mem mem) with u|u
    · rw [u] at e
      exact Or.inl (unique e.symm)
    rw [u] at e
    exact Or.inr (unique e.symm)
  intro e
  have mem : pairs P ∈ (Lewis.placements src).map byRight :=
    (table _).mpr (e.imp (congrArg pairs) (congrArg pairs))
  obtain ⟨ds,hd,he⟩ := List.mem_map.mp mem
  exact ⟨ds,hd,he ▸ (List.perm_insertionSort (fun a b => right a ≤ right b) ds).symm⟩

/-- The two possible partners of source vertex 1 are vertices 0 and 2,
in either presentation order. The comparison concerns their spin bits. -/
theorem prediction (h : Two src) (P Q : Perm (Fin 3))
    (a : Matches src P) (b : Matches src Q) (ne : P ≠ Q) :
    let g := differing (0 : Fin 3) 1
    read (overlap P Q) (diagonal P Q g) 1 1 = 2/5 ∧
    ∀ R : Perm (Fin 3), entry R R g = 1/2 := by
  have six := hexagon_reading
  dsimp only at six ⊢
  rw [finRotate_apply_zero] at six
  refine ⟨?_,fun R => baseline R 0 1 (by decide)⟩
  rcases (matches_iff h P).mp a with rfl|rfl <;>
    rcases (matches_iff h Q).mp b with rfl|rfl
  · exact (ne rfl).elim
  · exact six
  · rw [diagonal,overlap,entry_comm (finRotate 3) 1,entry_comm (finRotate 3) 1]
    unfold overlap diagonal Resonance.read at six
    unfold Resonance.read
    convert six using 1
    ring
  exact (ne rfl).elim

assert_kernel_only pair_eq
assert_kernel_only unique
assert_kernel_only benzene
assert_kernel_only pyridine
assert_kernel_only matches_iff
assert_kernel_only prediction
end TetraStereo.Combinatorics.UniversalStereo.Valence.SpinSource
