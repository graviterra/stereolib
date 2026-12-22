import TetraStereo.Replication.GraphEdges
import Mathlib.Data.Fintype.BigOperators

/-!
# Directing activation charges and counting every continuation

Every charge at i from j is counted once for each edge directed out
of i other than the edge back to j, weighted by that outgoing edge.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

namespace SplitFlow
variable {I : Type*} [Fintype I] [DecidableEq I]

def rest (d : I → I → ℕ) (i j : I) := ∑ k ∈ univ.erase j, d i k

def Can (G : Graph I) (d : I → I → ℕ) (i j : I) : Prop :=
  1 + ∑ k, d i k ≤ d i j + d j i ∧
  G.q i j * (1 + ∑ k, d i k) ≤ (G.q i j + 1) * d i j + d j i

def Arrows (G : Graph I) (d : I → I → ℕ) (R : I → I → Prop) : Prop :=
  (∀ i j, R i j → 0 < G.q i j ∧ Can G d i j ∧ ¬ R j i) ∧
  (∀ i j, 0 < G.q i j → R i j ∨ R j i)

variable {G : Graph I} {d : I → I → ℕ} {R : I → I → Prop}

omit [DecidableEq I] in
theorem direct (G : Graph I) (d : I → I → ℕ)
    (edge : ∀ i j, 0 < G.q i j → Can G d i j ∨ Can G d j i) :
    ∃ R, Arrows G d R := by
  let e := Fintype.equivFin I
  let R := fun i j => 0 < G.q i j ∧ Can G d i j ∧ (¬ Can G d j i ∨ e i < e j)
  refine ⟨R,fun i j h => ⟨h.1,h.2.1,fun t => ?_⟩,fun i j h => ?_⟩
  · exact (h.2.2.resolve_left (not_not.mpr t.2.1)).not_ge
      (t.2.2.resolve_left (not_not.mpr h.2.1)).le
  have rev : 0 < G.q j i := by rwa [G.symm]
  rcases lt_trichotomy (e i) (e j) with lt|eq|gt
  · by_cases a : Can G d i j
    · exact Or.inl ⟨h,a,Or.inr lt⟩
    exact Or.inr ⟨rev,(edge i j h).resolve_left a,Or.inl a⟩
  · obtain rfl := e.injective eq
    rw [G.diag] at h
    omega
  · by_cases a : Can G d j i
    · exact Or.inr ⟨rev,a,Or.inr gt⟩
    exact Or.inl ⟨h,(edge i j h).resolve_right a,Or.inl a⟩

omit [DecidableEq I] in
theorem rank (h : Arrows G d R) : ∃ r : I → ℕ, ∀ i j, R i j → r i < r j := by
  classical
  let r := fun i => ∑ k, if R k i then d i k else 0
  refine ⟨r,fun i j a => ?_⟩
  obtain ⟨_,c,back⟩ := h.1 i j a
  have le : r i + d i j ≤ ∑ k, d i k := by
    unfold r
    rw [← sum_erase_add _ _ (mem_univ j), if_neg back,add_zero]
    conv_rhs => rw [← sum_erase_add _ _ (mem_univ j)]
    apply Nat.add_le_add_right
    exact sum_le_sum fun k _ => by split <;> simp
  have ge : d j i ≤ r j := by
    have t := single_le_sum (s := univ) (f := fun k => if R k j then d j k else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa only [if_pos a] using t
  have := c.1
  omega

def weight (G : Graph I) (R : I → I → Prop) (i j : I) := if R i j then G.q i j else 0

private theorem charge (h : Arrows G d R) (i j : I) (a : R i j) :
    G.q i j + G.q i j * rest d i j ≤ d i j + d j i := by
  have t := (h.1 i j a).2.1.2
  rw [← add_sum_erase _ (d i) (mem_univ j)] at t
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at t
  unfold rest
  omega

theorem both (h : Arrows G d R) (i j : I) :
    G.q i j + (weight G R i j * rest d i j + weight G R j i * rest d j i)
      ≤ d i j + d j i := by
  by_cases a : R i j
  · simp only [weight,if_pos a,if_neg (h.1 i j a).2.2,zero_mul,add_zero]
    exact charge h i j a
  by_cases b : R j i
  · simp only [weight,if_neg a,if_pos b,zero_mul,zero_add,G.symm i j]
    rw [Nat.add_comm (d i j)]
    exact charge h j i b
  have z : G.q i j = 0 := Nat.eq_zero_of_not_pos fun p => (h.2 _ _ p).elim a b
  simp [weight,a,b,z]

private theorem swap (a d : I → I → ℕ) (i : I) :
    (∑ j, a i j * rest d i j) = ∑ j, d i j * rest a i j := by
  simp only [rest,← filter_ne',sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp [mul_ite,ne_comm,mul_comm]

omit [DecidableEq I] in
theorem doubleSum (x : I → I → ℕ) :
    (∑ i, ∑ j, (x i j + x j i)) = 2 * ∑ i, ∑ j, x i j := by
  simp only [sum_add_distrib,two_mul]
  rw [sum_comm (f := fun i j => x j i)]

theorem continuations (h : Arrows G d R) :
    (∑ i, ∑ j, G.q i j) + 2 * (∑ i, ∑ j, d i j * rest (weight G R) i j)
      ≤ 2 * ∑ i, ∑ j, d i j := by
  have t := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => both h i j
  rw [doubleSum d] at t
  have eq := doubleSum (fun i j => weight G R i j * rest d i j)
  simp only [sum_add_distrib] at t eq
  simp_rw [swap (weight G R) d] at eq t
  omega

#print axioms direct
#print axioms rank
#print axioms continuations
end SplitFlow
end Replication.GraphMargin
