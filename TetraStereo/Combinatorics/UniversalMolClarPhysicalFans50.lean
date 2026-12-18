import TetraStereo.Combinatorics.UniversalMolClarPhysicalJointAudit50
import TetraStereo.Combinatorics.UniversalMolClarPhysicalOverlapping

/-! # Stars of failing pairs on 50 sites

For every center, each row records a collision index in the seven
examples, a leaf, and a reference to the partial pivot certificate
for this spoke. Index zero means that the star has one spoke only.
-/
namespace TetraStereo.Clar.Physical.Tile.Fan
open Finset Patch50
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def data : Site → List (Fin 7 × Site × Fin 65) := Sum.elim
  ![
    [(0,.inr 0,0)],
    [(0,.inr 0,0)],
    [(0,.inr 0,0)],
    [(0,.inr 0,0)],
    [(0,.inr 0,0)],
    [(0,.inr 0,0)],
    [(0,.inr 3,4),(2,.inr 18,45),(4,.inl 17,58),(6,.inl 11,57)],
    [(3,.inr 0,0)],
    [(1,.inr 0,0)],
    [(0,.inr 4,9),(1,.inr 15,41),(2,.inl 20,59),(3,.inr 20,52)],
    [(0,.inr 1,2),(1,.inr 11,30),(2,.inr 18,46),(3,.inl 15,61),(4,.inr 14,40)],
    [(0,.inr 4,10),(1,.inr 21,54),(2,.inr 18,47),(4,.inl 10,60),(6,.inl 6,57)],
    [(1,.inr 0,0)],
    [(1,.inr 0,0)],
    [(2,.inr 0,0)],
    [(0,.inr 4,11),(1,.inr 11,31),(2,.inr 23,55),(3,.inl 10,61)],
    [(0,.inr 4,12),(1,.inl 12,62),(2,.inr 17,43),(3,.inr 5,14),(4,.inr 13,37),(5,.inl 17,64)],
    [(0,.inl 1,56),(1,.inr 6,17),(2,.inr 18,48),(4,.inr 8,22),(5,.inl 16,64)],
    [(1,.inr 0,0)],
    [(2,.inr 0,0)],
    [(2,.inr 0,0)],
    [(0,.inr 4,13),(1,.inl 12,63),(2,.inr 18,49),(3,.inr 5,15)],
    [(1,.inr 0,0)],
    [(2,.inr 0,0)],
    [(2,.inr 0,0)]]
  ![
    [(0,.inr 1,0)],
    [(0,.inr 0,0)],
    [(0,.inr 0,0)],
    [(0,.inr 0,0)],
    [(0,.inr 0,0)],
    [(3,.inr 0,0)],
    [(1,.inr 0,0)],
    [(0,.inr 0,0)],
    [(0,.inr 1,1),(1,.inr 11,19),(2,.inr 18,21),(4,.inl 17,22),(6,.inr 13,20)],
    [(0,.inr 3,3),(1,.inl 12,26),(2,.inr 18,25),(4,.inr 14,24),(5,.inr 10,23)],
    [(1,.inr 21,28),(2,.inr 18,27),(4,.inr 8,18),(5,.inr 9,23)],
    [(1,.inr 0,0)],
    [(0,.inr 4,5),(1,.inl 12,33),(2,.inl 20,34),(3,.inl 7,32)],
    [(0,.inr 4,6),(1,.inr 11,29),(2,.inr 23,35),(3,.inl 7,36),(4,.inl 16,37),(6,.inr 8,20)],
    [(0,.inr 4,7),(1,.inr 6,16),(2,.inr 18,38),(3,.inr 19,39),(4,.inr 9,24)],
    [(1,.inr 0,0)],
    [(1,.inr 0,0)],
    [(2,.inr 0,0)],
    [(2,.inr 0,0)],
    [(0,.inr 4,8),(1,.inl 12,50),(2,.inr 17,42),(3,.inr 14,39)],
    [(0,.inl 5,51),(1,.inl 12,53),(2,.inr 18,44),(3,.inl 9,52)],
    [(1,.inr 0,0)],
    [(2,.inr 0,0)],
    [(2,.inr 0,0)],
    [(2,.inr 0,0)]]

def rate (i : Site) := (data i).length
def guard (i : Site) (k : Fin (rate i)) := ((data i).get k).1
def leaf (i : Site) (k : Fin (rate i)) := ((data i).get k).2.1
def entry (i : Site) (k : Fin (rate i)) := ((data i).get k).2.2

theorem certified : ∀ i k, i ≠ leaf i k ∧
    ¬survives (certificates (guard i k)) i (leaf i k) := by
  unfold survives
  decide +kernel

theorem injective (i : Site) : Function.Injective (leaf i) := by
  have p : ∀ i k l, leaf i k = leaf i l → k = l := by decide +kernel
  exact fun _ _ => p i _ _

theorem sufficient : ∀ i j,
    (∀ k, survives (certificates (guard i k)) i j) → survivesAll i j := by
  unfold survivesAll survives
  decide +kernel

theorem profile : ∀ i, rate i = Sum.elim
    ![1,1,1,1,1,1,4,1,1,4,5,5,1,1,1,4,6,5,1,1,1,4,1,1,1]
    ![1,1,1,1,1,1,1,1,5,5,4,1,4,6,5,1,1,1,1,4,4,1,1,1,1] i := by decide +kernel

theorem max : ∀ i, rate i ≤ 6 ∧
    (rate i = 6 ↔ i = .inr 13 ∨ i = .inl 16) := by decide +kernel

assert_kernel_only certified
assert_kernel_only sufficient
assert_kernel_only profile
assert_kernel_only max
end TetraStereo.Clar.Physical.Tile.Fan
