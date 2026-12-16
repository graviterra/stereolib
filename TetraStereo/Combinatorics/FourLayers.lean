import TetraStereo.Combinatorics.FourLocal

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

def ones (x : ZMod n → Bool) := univ.filter fun i => x i = true

def wt (x : ZMod n → Bool) : ℝ := ∑ i, raw i x

theorem wt_card (x : ZMod n → Bool) : wt x = ((ones x).card : ℝ) := by
  simp only [wt,ones,raw,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem wt_order : Order raw 1 (wt (n := n)) :=
  Order.sum' (f := raw) _ (fun i => .point i)

theorem wt_flip (x : ZMod n → Bool) : wt (flip x) = n - wt x := by
  have a (i : ZMod n) : raw i (flip x) = 1 - raw i x := by
    cases t : x i <;> simp [raw,flip,t]
  simp [wt,a,sum_sub_distrib,ZMod.card]

theorem wt_step (x : ZMod n → Bool) (a : ZMod n) (d : (ZMod n)ˣ) :
    wt (step a d x) = wt x := Equiv.sum_comp (gridPerm a d) (fun i => raw i x)

def balance (x : ZMod n → Bool) := wt x * (n - wt x)

theorem wt_layer (h : scans 2 w = scans 2 v) : wt v = wt w ∨ wt v = wt (flip w) := by
  have stable : Stable (balance (n := n)) := by
    constructor
    · intro x; rw [balance,balance,wt_flip];ring
    intro a d x; rw [balance,balance,wt_step]
  have same := invariant_eq h (wt_order.mul
    (((Order.const n).raise (show 0 ≤ 1 by decide)).sub wt_order)) stable
  rw [wt_flip]
  have t : (wt v - wt w) * (wt v - ((n:ℝ) - wt w)) = 0 := by
    change wt w * (n - wt w) = wt v * (n - wt v) at same
    linarith
  exact or_iff_not_imp_left.mpr fun ne =>
    sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ne))

def allUp (A : Finset (ZMod n)) (x : ZMod n → Bool) := ∏ i ∈ A, raw i x

omit [NeZero n] in
theorem match_order (A : Finset (ZMod n)) : Order raw A.card (allUp A) := by
  induction A using Finset.induction_on with
  | empty => simpa only [allUp,card_empty,prod_empty] using
      (Order.const (site := raw (S := ZMod n)) 1)
  | @insert a s ha ih =>
    have e : allUp (insert a s) = fun x => raw a x * allUp s x := by
      funext x; rw [allUp,allUp,prod_insert ha]
    rw [e,card_insert_of_notMem ha,Nat.add_comm]
    exact (Order.point _).mul ih

theorem match_self (x : ZMod n → Bool) : allUp (ones x) x = 1 :=
  prod_eq_one fun _ hi => if_pos (mem_filter.mp hi).2

theorem match_unique {x y : ZMod n → Bool}
    (t : wt x = wt y) (h : allUp (ones x) y ≠ 0) : x = y := by
  have sub : ones x ⊆ ones y := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra neg
    exact h (prod_eq_zero hi (by simp [raw,neg]))
  rw [wt_card,wt_card] at t
  have e := eq_of_subset_of_card_le sub (by exact_mod_cast t.ge)
  funext i
  have a : i ∈ ones x ↔ i ∈ ones y := by rw [e]
  simp only [ones,mem_filter,mem_univ,true_and] at a
  exact Bool.eq_iff_iff.mpr a

assert_kernel_only wt_layer
assert_kernel_only match_unique

end
end TetraStereo.Four
