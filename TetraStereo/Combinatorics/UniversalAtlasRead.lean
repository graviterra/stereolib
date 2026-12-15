import TetraStereo.KernelOnly
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic

/-!
# Reconstruction by an anchor and three row queries

The pivot scan uses the diagonal. The rank-one term uses only the
pivot row. Each subsequent diagonal or row query can be evaluated from
the original entry and the pivot rows already acquired. No symmetry of
the unqueried entries is needed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas

variable {I α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

def pivot (xs : List I) (K : I → I → α) := xs.find? fun i => decide (0 < K i i)

def term (K : I → I → α) (a i j : I) := K a i * K a j / K a a

def reduce (K : I → I → α) (a i j : I) := K i j - term K a i j

def recover (xs : List I) (K : I → I → α) : ℕ → I → I → α
  | 0 => fun _ _ => 0
  | k+1 =>
    match pivot xs K with
    | none => fun _ _ => 0
    | some a =>
      let F := recover xs (reduce K a) k
      fun i j => term K a i j + F i j

def seed [DecidableEq I] (B : I → I → α) (o i j : I) :=
  if i = j then B o i else (B o i + B o j - B i j)/2

def distances (G : I → I → α) (i j : I) := G i i + G j j - 2*G i j

def rebuild [DecidableEq I] (xs : List I) (o : I) (B : I → I → α) :=
  distances (recover xs (seed B o) 3)

end TetraStereo.Combinatorics.UniversalStereo.Atlas
