import TetraStereo.Combinatorics.UniversalGaugeMeter
import Mathlib.Data.List.Pi

/-! # Finite choices at every site

Pair consecutive options and repeat an unmatched last entry. Each product
of pairs is solved by the binary kernel. Empty sites and the empty product
have different meanings. Arbitrary local states can include permutations
of a whole group, or placements of a rigid block.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge
open Relation
variable {I A W : Type}

namespace Palette
variable {n : ℕ}

def pairs : List A → List (Bool → A)
  | [] => []
  | [a] => [fun _ => a]
  | a::b::xs => (fun t => if t then b else a) :: pairs xs

theorem count_pairs (xs : List A) : (pairs xs).length = (xs.length+1)/2 := by
  match xs with
  | [] => norm_num [pairs]
  | [_] => norm_num [pairs]
  | a::b::ys => rw [pairs,List.length_cons,count_pairs ys,List.length_cons,List.length_cons]; omega

theorem pairs_iff (a : A) (xs : List A) :
    a ∈ xs ↔ ∃ p ∈ pairs xs, ∃ t, p t = a := by
  match xs with
  | [] => simp [pairs]
  | [b] => simp [pairs,eq_comm]
  | b::c::ys =>
    rw [pairs,List.mem_cons,List.mem_cons,pairs_iff a ys]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    simp [Bool.exists_bool,eq_comm,or_assoc]

abbrev Box (n : ℕ) (A : Type) := Fin n → Bool → A

def boxes (P : Fin n → List A) : List (Box n A) :=
  (List.pi (List.finRange n) (fun i => pairs (P i))).map fun f i => f i (List.mem_finRange _)

theorem boxes_iff (P : Fin n → List A) (b : Box n A) :
    b ∈ boxes P ↔ ∀ i, b i ∈ pairs (P i) := by
  rw [boxes,List.mem_map]
  constructor
  · rintro ⟨f,m,rfl⟩ i
    exact (List.mem_pi _ _).mp m i _
  intro h
  exact ⟨fun i _ => b i,(List.mem_pi _ _).mpr fun i _ => h i,rfl⟩

theorem count_boxes (P : Fin n → List A) :
    (boxes P).length = ((List.finRange n).map fun i => ((P i).length+1)/2).prod := by
  rw [boxes,List.length_map]
  suffices ∀ js : List (Fin n), (List.pi js (fun i => pairs (P i))).length =
      (js.map fun i => ((P i).length+1)/2).prod from this _
  intro js
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [List.pi_cons,List.length_flatMap,List.map_cons,List.prod_cons]
    simp [ih,count_pairs]

def assign (b : Box n A) (x : Fin n → Bool) := fun i => b i (x i)

theorem assemble (P : Fin n → List A) (g : Fin n → A) :
    (∀ i, g i ∈ P i) ↔ ∃ b ∈ boxes P, ∃ x, assign b x = g := by
  constructor
  · intro h
    have all (i : Fin n) := (pairs_iff _ _).mp (h i)
    choose b m e using all
    choose x hx using e
    exact ⟨b,(boxes_iff _ _).mpr m,x,funext hx⟩
  rintro ⟨b,m,x,rfl⟩ i
  exact (pairs_iff _ _).mpr ⟨b i,(boxes_iff _ _).mp m i,x i,rfl⟩

structure PairCost (n : ℕ) (A W : Type) where
  u : Fin n
  v : Fin n
  cost : A → A → W

def restrict (b : Box n A) (r : PairCost n A W) : Reading (Fin n) W :=
  ⟨r.u,r.v,fun s t => r.cost (b r.u s) (b r.v t)⟩

def All (val : W → ℝ) (rs : List (PairCost n A W)) (ε : ℝ) (g : Fin n → A) :=
  ∀ r ∈ rs, val (r.cost (g r.u) (g r.v)) ≤ ε

theorem restrict_iff (val : W → ℝ) (rs : List (PairCost n A W)) (ε : ℝ)
    (b : Box n A) (x : Fin n → Bool) :
    Fits val (rs.map (restrict b)) ε x ↔ All val rs ε (assign b x) := by
  simp [Fits,All,assign,restrict]

assert_kernel_only pairs_iff
assert_kernel_only count_pairs
assert_kernel_only boxes_iff
assert_kernel_only count_boxes
assert_kernel_only assemble
assert_kernel_only restrict_iff
end Palette

end TetraStereo.Combinatorics.UniversalStereo.Gauge
