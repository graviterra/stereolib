import TetraStereo.Combinatorics.FourParity

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {k : ℕ}

def paritySign (w : Fin (k+1) → Bool) := ∏ i, spin (w i)

private def toggle (i : Fin (k+1)) : Equiv.Perm (Fin (k+1) → Bool) where
  toFun w j := if j = i then !w j else w j
  invFun w j := if j = i then !w j else w j
  left_inv w := by funext j; by_cases h : j = i <;> simp [h]
  right_inv w := by funext j; by_cases h : j = i <;> simp [h]

theorem cancel_parity (xs : List (Fin (k+1))) (l : xs.length ≤ k) :
    ∑ w, paritySign w * product xs w = 0 := by
  have miss : ∃ i, i ∉ xs := by
    by_contra! full
    have e := card_le_card (show univ ⊆ xs.toFinset from fun i _ => List.mem_toFinset.mpr (full i))
    rw [card_univ,Fintype.card_fin] at e
    exact (Nat.not_succ_le_self k) (e.trans (xs.toFinset_card_le.trans l))
  obtain ⟨i,hi⟩ := miss
  have same (w : Fin (k+1) → Bool) : product xs (toggle i w) = product xs w := by
    unfold product
    congr 1
    apply List.map_congr_left
    intro j hj
    have t : j ≠ i := fun e => hi (e ▸ hj)
    simp [toggle,t]
  have neg (w : Fin (k+1) → Bool) : paritySign (toggle i w) = -paritySign w := by
    unfold paritySign
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => spin (w j)) (mem_univ i)]
    have head : spin (toggle i w i) = -spin (w i) := by
      cases a : w i <;> simp [toggle,a,spin]
    rw [head,neg_mul]
    congr 2
    refine prod_congr rfl fun j hj => ?_
    simp [toggle,(mem_erase.mp hj).1]
  have h := Equiv.sum_comp (toggle i) (fun w => paritySign w * product xs w)
  simp only [neg,same,neg_mul,sum_neg_distrib] at h
  linarith

theorem parity_invisible (k : ℕ) : Invisible k univ (@paritySign k) := by
  intro f hf
  have e := expand hf
  clear hf
  induction e with
  | term c xs l =>
    simp only [mul_left_comm (paritySign _) c,← mul_sum,cancel_parity xs l,mul_zero]
  | add _ _ a b => simp only [mul_add,sum_add_distrib,a,b,add_zero]
  | sub _ _ a b => simp only [mul_sub,sum_sub_distrib,a,b,sub_zero]

/-- Equality at the signed support bound for every k. -/
theorem tight_support (k : ℕ) :
    Invisible k univ (@paritySign k) ∧
    (univ.filter (fun w => 0 < @paritySign k w)).card = 2^k ∧
    (univ.filter (fun w => @paritySign k w < 0)).card = 2^k := by
  refine ⟨parity_invisible k,?_⟩
  obtain ⟨a,b⟩ := support_bound (parity_invisible k)
    ⟨fun _ => true,mem_univ _,by simp [paritySign,spin]⟩
  have d : Disjoint (univ.filter (fun w => 0 < @paritySign k w))
      (univ.filter (fun w => @paritySign k w < 0)) :=
    disjoint_left.mpr fun _ h t => (mem_filter.mp h).2.not_ge (mem_filter.mp t).2.le
  have c := card_le_univ ((univ.filter (fun w => 0 < @paritySign k w)) ∪
    (univ.filter (fun w => @paritySign k w < 0)))
  rw [card_union_of_disjoint d,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_succ] at c
  omega

assert_kernel_only tight_support

end
end TetraStereo.Four
