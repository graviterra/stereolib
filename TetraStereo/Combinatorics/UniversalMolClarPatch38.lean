import TetraStereo.Combinatorics.UniversalMolClarSolid
import TetraStereo.Combinatorics.UniversalMolClarDiskCheck
import TetraStereo.Combinatorics.UniversalMolClarCensus

/-! # A 38-site disk with five sextets and 136 drawings

The patch is the central disk of radius two with seven cells
removed. The price certificate is independent of the matching census.
-/
namespace TetraStereo.Clar.Patch38
open Finset Equiv Hex Matching
open scoped Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

abbrev Idx := Fin 19
def G : Patch Idx where
  right := ![[0, 1],
    [1, 2],
    [3, 4],
    [0, 4, 5],
    [1, 5, 6],
    [2, 6, 7],
    [3, 8, 9],
    [4, 9, 10],
    [5, 10, 11],
    [6, 11, 12],
    [7, 12],
    [8, 13],
    [9, 13, 14],
    [10, 14, 15],
    [11, 15, 16],
    [12, 16],
    [13, 17],
    [14, 17, 18],
    [15, 18]]
  left := ![[0, 3],
    [0, 1, 4],
    [1, 5],
    [2, 6],
    [2, 3, 7],
    [3, 4, 8],
    [4, 5, 9],
    [5, 10],
    [6, 11],
    [6, 7, 12],
    [7, 8, 13],
    [8, 9, 14],
    [9, 10, 15],
    [11, 12, 16],
    [12, 13, 17],
    [13, 14, 18],
    [14, 15],
    [16, 17],
    [17, 18]]
  price := ![0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 1, 1, 2, 2, 0, 1, 2, 0]
def leftPos : Idx → Point := ![(-1, -1), (0, -2), (1, -3), (-2, 1), (-1, 0), (0, -1), (1, -2), (2, -3), (-2, 2), (-1, 1), (0, 0), (1, -1), (2, -2), (-1, 2), (0, 1), (1, 0), (2, -1), (0, 2), (1, 1)]
def rightPos : Idx → Point := ![(-1, -2), (0, -3), (-2, 0), (-1, -1), (0, -2), (1, -3), (-2, 1), (-1, 0), (0, -1), (1, -2), (2, -3), (-2, 2), (-1, 1), (0, 0), (1, -1), (2, -2), (-1, 2), (0, 1), (1, 0)]
def chart : Chart G.edge where
  L := leftPos
  R := rightPos
  li := by
    have h : ∀ i j, leftPos i = leftPos j → i = j := by decide +kernel
    exact fun {i j} => h i j
  ri := by
    have h : ∀ i j, rightPos i = rightPos j → i = j := by decide +kernel
    exact fun {i j} => h i j
  near := by unfold Patch.edge Neighbor; decide +kernel


def P : Perm Idx where
  toFun := ![0, 1, 3, 4, 6, 2, 8, 10, 5, 11, 7, 13, 9, 14, 16, 12, 17, 18, 15]
  invFun := ![0, 1, 5, 2, 3, 8, 4, 10, 6, 12, 7, 9, 15, 11, 13, 18, 14, 16, 17]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
theorem allowedP : Allowed G.edge P := by unfold Allowed Patch.edge; decide +kernel

def Q : Perm Idx where
  toFun := ![1, 2, 4, 0, 5, 7, 3, 9, 10, 6, 12, 8, 14, 15, 11, 16, 13, 17, 18]
  invFun := ![3, 0, 1, 6, 2, 4, 9, 5, 11, 7, 8, 14, 10, 16, 12, 13, 15, 17, 18]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
theorem allowedQ : Allowed G.edge Q := by unfold Allowed Patch.edge; decide +kernel

def R : Perm Idx where
  toFun := ![0, 1, 3, 5, 6, 2, 8, 4, 10, 11, 7, 13, 9, 14, 16, 12, 17, 18, 15]
  invFun := ![0, 1, 5, 2, 7, 3, 4, 10, 6, 12, 8, 9, 15, 11, 13, 18, 14, 16, 17]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
theorem allowedR : Allowed G.edge R := by unfold Allowed Patch.edge; decide +kernel

def S : Perm Idx where
  toFun := ![1, 2, 4, 0, 5, 7, 3, 9, 11, 6, 12, 8, 14, 10, 15, 16, 13, 17, 18]
  invFun := ![3, 0, 1, 6, 2, 4, 9, 5, 11, 7, 13, 8, 10, 16, 12, 14, 15, 17, 18]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
theorem allowedS : Allowed G.edge S := by unfold Allowed Patch.edge; decide +kernel

def T : Perm Idx where
  toFun := ![0, 2, 3, 5, 1, 6, 9, 4, 10, 12, 7, 8, 13, 15, 11, 16, 17, 14, 18]
  invFun := ![0, 4, 1, 2, 7, 3, 5, 10, 11, 6, 8, 14, 9, 12, 17, 13, 15, 16, 18]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
theorem allowedT : Allowed G.edge T := by unfold Allowed Patch.edge; decide +kernel

def U : Perm Idx where
  toFun := ![0, 1, 4, 5, 6, 2, 3, 9, 10, 11, 7, 8, 14, 15, 16, 12, 13, 17, 18]
  invFun := ![0, 1, 5, 6, 2, 3, 4, 10, 11, 7, 8, 9, 15, 16, 12, 13, 14, 17, 18]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
theorem allowedU : Allowed G.edge U := by unfold Allowed Patch.edge; decide +kernel

def V : Perm Idx where
  toFun := ![1, 2, 3, 0, 5, 7, 8, 4, 10, 6, 12, 13, 9, 14, 11, 16, 17, 18, 15]
  invFun := ![3, 0, 1, 2, 7, 4, 9, 5, 6, 12, 8, 14, 10, 11, 13, 18, 15, 16, 17]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
theorem allowedV : Allowed G.edge V := by unfold Allowed Patch.edge; decide +kernel

def region : Idx → Option (Fin 5) := ![none, some 0, none, some 1, some 0, some 0, some 2, some 1, some 1, some 3, none, some 2, some 2, some 4, some 3, some 3, none, some 4, some 4]

theorem lower : Sextets G.edge 5 := by
  refine ⟨P,T,region,allowedP,allowedT,?_,?_,?_⟩ <;> decide +kernel

theorem upper (n : ℕ) (s : Pack G.edge n) : n ≤ 5 := by
  have mirror : G.mirrored := by unfold Patch.mirrored; decide +kernel
  have bound := s.budget mirror 4 4 (by decide +kernel)
  have total : ∑ i, G.price i = 23 := by decide +kernel
  rw [total] at bound
  omega

theorem clar : ClarNumber G.edge 5 := ⟨lower,fun n h => upper n h.pack⟩
theorem capacity : Sharp G.edge 5 := sharp chart lower.pack upper

theorem drawings : Fintype.card (Drawing G.edge) = 136 := by
  rw [Search.card (by decide +kernel)]
  decide +kernel

assert_kernel_only clar
assert_kernel_only capacity
assert_kernel_only drawings

def cells : Finset Point := ([(-2, 0), (-2, 1), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (0, -3), (0, -2), (0, -1), (0, 0), (1, -3), (1, -2)] : List Point).toFinset
def rimPath : List (Idx ⊕ Idx) := [.inr 0, .inl 1, .inr 1, .inl 2, .inr 5, .inl 7, .inr 10, .inl 12, .inr 15, .inl 16, .inr 14, .inl 15, .inr 18, .inl 18, .inr 17, .inl 17, .inr 16, .inl 13, .inr 11, .inl 8, .inr 6, .inl 3, .inr 2, .inl 4, .inr 3, .inl 0]

local instance : DecidableRel G.edge := fun i j => inferInstanceAs (Decidable (j ∈ G.right i))
theorem disk : Solid chart cells := by
  refine certify rimPath 4 ?_ ?_ ?_ ?_ ?_ ?_
  · unfold BoundaryCells
    constructor <;> unfold Patch.edge <;> decide +kernel
  · unfold ConvexRows
    decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [← List.mem_toFinset]; decide +kernel
  · simp only [← List.mem_toFinset]; decide +kernel

assert_kernel_only disk

end TetraStereo.Clar.Patch38
