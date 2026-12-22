import TetraStereo.Replication.SplitFlow
import TetraStereo.Replication.GraphOrder

/-!
# Lower bounds from a cheaper graph with decreasing path counts

Use the reverse of the activation order. A cheaper graph H can charge
its path sum whenever its path counts grow by at least the edge factor.
Even the removed units of edge weight must still be paid once.
-/
noncomputable section
namespace Replication.GraphMargin.SplitFlow
open Finset
variable {I : Type*} [Fintype I]

private theorem local_cost {x a b p r q t : ℕ} (src : 1 ≤ p) (pos : 1 ≤ r) (room : a < x)
    (can : q * x ≤ (q+1)*a + b) (le : t ≤ q)
    (rise : t = 0 ∨ (t+1)*r ≤ p) :
    t*r*x + (q-t) ≤ p*a + r*b := by
  have eq : x = a+(x-a) := by omega
  have paid : q * (x-a) ≤ a+b := by
    rw [eq,Nat.mul_add,Nat.add_mul,Nat.one_mul] at can
    omega
  rcases rise with z|hi
  · subst t
    have rpay := Nat.le_mul_of_pos_left b pos
    have ppay := Nat.le_mul_of_pos_left a src
    have qpay := Nat.le_mul_of_pos_right q (show 0 < x-a by omega)
    simp only [zero_mul,zero_add,Nat.sub_zero]
    omega
  have inc : t*(x-a) + (q-t) ≤ a+b := by
    apply le_trans _ paid
    calc
      _ ≤ t*(x-a) + (q-t)*(x-a) := Nat.add_le_add_left
          (Nat.le_mul_of_pos_right _ (by omega)) _
      _ = _ := by rw [← Nat.add_mul,Nat.add_sub_of_le le]
  have main := Nat.mul_le_mul_left r inc
  rw [Nat.mul_add,Nat.mul_add,← mul_assoc r t _, mul_comm r t] at main
  have extra := Nat.le_mul_of_pos_left (q-t) pos
  have first := Nat.mul_le_mul_right a hi
  rw [Nat.add_mul,one_mul,Nat.add_mul] at first
  conv_lhs => rw [eq,Nat.mul_add]
  omega

/-- Reverse rank makes the predecessors of i precisely its targets on
edges of G. Ties are allowed on pairs of weight zero. -/
theorem potential {G H : Graph I} {d : I → I → ℕ} (f : I → ℕ)
    (edge : ∀ i j, 0 < G.q i j →
      (f j < f i ∧ Can G d i j) ∨ (f i < f j ∧ Can G d j i))
    (le : ∀ i j, H.q i j ≤ G.q i j)
    (rise : ∀ i j, f j < f i → 0 < H.q i j →
      (H.q i j + 1) * paths H f j ≤ paths H f i) :
    2 * (∑ i, paths H f i) + (∑ i, ∑ j, (G.q i j - H.q i j)) ≤
      2 * ∑ i, (1 + ∑ j, d i j) := by
  let x := fun i => 1 + ∑ j, d i j
  let p := paths H f
  let bill := fun i j => if f j < f i then H.q i j * p j * x i else 0
  let paid := fun i j => p i * d i j
  have pos (i) : 1 ≤ p i := by unfold p; rw [paths]; omega
  have one (i j) (e : f j < f i) (c : Can G d i j) :
      bill i j + bill j i + (G.q i j - H.q i j) ≤ paid i j + paid j i := by
    simp only [bill,if_pos e,if_neg (not_lt.mpr e.le),add_zero]
    have room : d i j < x i := by
      have t := single_le_sum (s := univ) (f := d i) (fun _ _ => Nat.zero_le _) (mem_univ j)
      unfold x
      omega
    exact local_cost (pos i) (pos j) room c.2 (le i j)
      ((Nat.eq_zero_or_pos _).imp_right (rise i j e))
  have pair (i j) : bill i j + bill j i + (G.q i j - H.q i j) ≤ paid i j + paid j i := by
    by_cases h : 0 < G.q i j
    · rcases edge i j h with ⟨e,c⟩|⟨e,c⟩
      · exact one i j e c
      rw [add_comm (bill i j),add_comm (paid i j),G.symm,H.symm]
      exact one j i e c
    have z := Nat.eq_zero_of_not_pos h
    have v := Nat.eq_zero_of_le_zero ((le i j).trans_eq z)
    simp [bill,z,v,H.symm j i]
  have sum := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair i j
  have db := doubleSum bill
  simp only [sum_add_distrib] at sum db
  have dp := doubleSum paid
  simp only [sum_add_distrib] at dp
  have balance (i) : x i + (∑ j, bill i j) = p i + ∑ j, paid i j := by
    calc
      _ = p i * x i := by
        conv_rhs => unfold p; rw [paths,add_mul,one_mul,sum_mul]
        refine congrArg (x i + ·) (sum_congr rfl fun j _ => ?_)
        by_cases e : f j < f i <;> simp [e,bill,p]
      _ = _ := by simp only [x,Nat.mul_add,Nat.mul_one,mul_sum,paid]
  have t := sum_congr (show (univ : Finset I) = univ from rfl) (fun i _ => balance i)
  rw [sum_add_distrib (f := x),sum_add_distrib (f := p)] at t
  change 2 * (∑ i, p i) + _ ≤ 2 * ∑ i, x i
  omega

/-- The path count grows by a full factor at every comparison in
a constant-weight complete graph. -/
theorem rise_uniform (H : Graph I) (q : ℕ) (base : ∀ i j, i ≠ j → H.q i j = q)
    (f : I → ℕ) (i j : I) (e : f j < f i) :
    (H.q i j + 1) * paths H f j ≤ paths H f i := by
  classical
  let W := fun i k => if f k < f i then H.q i k * paths H f k else 0
  have eq (i) : paths H f i = 1 + ∑ k, W i k := by
    conv_lhs => rw [paths]
    refine congrArg (1 + ·) (sum_congr rfl fun k _ => ?_)
    by_cases h : f k < f i <;> simp [W,h]
  have less : (∑ k ∈ univ.erase j, W j k) ≤ ∑ k ∈ univ.erase j, W i k := by
    apply sum_le_sum
    intro k hk
    by_cases a : f k < f j
    · have ne : i ≠ k := fun l => (a.trans e).ne (congrArg f l.symm)
      simp only [W,if_pos a,if_pos (a.trans e),base j k (mem_erase.mp hk).1.symm,base i k ne,le_refl]
    simp [W,a]
  have big := eq i
  have small := eq j
  rw [← add_sum_erase _ _ (mem_univ j)] at big small
  rw [show W i j = H.q i j * paths H f j by simp [W,e]] at big
  rw [show W j j = 0 by simp [W]] at small
  rw [Nat.add_mul,one_mul]
  omega

#print axioms potential
#print axioms rise_uniform
end Replication.GraphMargin.SplitFlow
