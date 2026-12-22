import TetraStereo.Gaussian.ShearCube

/-!
# Graviterra — a canonical pair of halves in each exterior tensor stage

The outermost tensor slot already consists of two identical halves.
Use the projection onto the first and the exchange of these halves,
on every frame separately. Both commute with the shear. The projection
also commutes with the cubing intertwiner. This removes any dependence
on a choice of pairing of the frames.
-/

noncomputable section
namespace Graviterra.Probe

open Shear

variable (V : Type) [AddCommGroup V]

def pick : AddMonoid.End (V × V) := diag 1 0

def exchange : AddMonoid.End (V × V) where
  toFun x := (x.2,x.1)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma pick_commutes (A : AddMonoid.End V) : pick V * diag A A = diag A A * pick V := by
  exact AddMonoidHom.ext fun _ => Prod.ext rfl (map_zero A).symm

lemma exchange_commutes (A : AddMonoid.End V) :
    exchange V * diag A A = diag A A * exchange V := rfl

lemma pick_exchange : pick V * exchange V + exchange V * pick V = exchange V := by
  exact AddMonoidHom.ext fun x => Prod.ext (add_zero x.2) (zero_add x.1)

def left (N : ℕ) : (m : ℕ) → AddMonoid.End (Stage N m)
  | 0 => 1
  | m+1 => pick (Half (Stage N m))

def swap (N : ℕ) : (m : ℕ) → AddMonoid.End (Stage N m)
  | 0 => 1
  | m+1 => exchange (Half (Stage N m))

variable (N m : ℕ)

lemma left_left : left N m * left N m = left N m := by cases m <;> rfl

lemma swap_swap : swap N m * swap N m = 1 := by cases m <;> rfl

lemma left_U : left N m * U N m = U N m * left N m := by
  cases m with
  | zero => rfl
  | succ m => exact pick_commutes _ (half (U N m))

lemma left_L : left N m * L N m = L N m * left N m := by
  cases m with
  | zero => rfl
  | succ m => exact pick_commutes _ (affineHalf (L N m) 3 0)

lemma swap_U : swap N m * U N m = U N m * swap N m := by
  cases m with
  | zero => rfl
  | succ m => exact exchange_commutes _ (half (U N m))

lemma left_swap (hm : 0 < m) :
    left N m * swap N m + swap N m * left N m = swap N m := by
  cases m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ m => exact pick_exchange _

#print axioms left_left
#print axioms swap_swap
#print axioms left_U
#print axioms left_L
#print axioms swap_U
#print axioms left_swap

end Graviterra.Probe
