import TetraStereo.Combinatorics.UniversalMolClarPhysicalContrast

/-! # All four exact joint probabilities at any separating edge -/
namespace TetraStereo.Clar.Physical
open Equiv Quantum Product Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E} {i j : I}

theorem collision.half (h : collision P Q R S) (m : used P Q i j) (n : ¬used R S i j)
    (x y : Bool) :
    (edgeValue i j x y P.val - edgeValue i j x y Q.val)^2 = 1/4 := by
  have k : ¬(P.val i = j ∧ Q.val i = j) := fun e => n (Or.inl ((h.doubled _ _).mp e).1)
  rcases m with a|b
  · have b : Q.val i ≠ j := fun e => k ⟨a,e⟩
    by_cases u : x = y <;> norm_num [edgeValue,a,b,u]
  · have a : P.val i ≠ j := fun e => k ⟨e,b⟩
    by_cases u : x = y <;> norm_num [edgeValue,a,b,u]

theorem collision.four (h : collision P Q R S) (m : used P Q i j) (n : ¬used R S i j)
    (x y : Bool) :
    probability P Q R S i j x y = (if x = y then 1 else 9) / 2^(Fintype.card I+4) ∧
    probability R S P Q i j x y = 5 / 2^(Fintype.card I+4) := by
  have a : edgeValue i j x y R.val = 1/2 := if_neg (fun e => n (Or.inl e))
  have b : edgeValue i j x y S.val = 1/2 := if_neg (fun e => n (Or.inr e))
  have k : probability R S P Q i j x y = 5 / 2^(Fintype.card I+4) := by
    rw [response,strength_eq (real_value ..) (real_value ..) (real_value ..) (real_value ..),
      a,b,h.half m n,pow_add,div_eq_mul_inv (5:ℂ),mul_inv]
    ring
  refine ⟨?_,k⟩
  have g := h.contrast i j x y
  rw [if_pos m,if_neg n,sub_zero,mul_one,k,pow_add,pow_add] at g
  rw [pow_add]
  unfold sign at g
  split_ifs at g ⊢ <;> simp only [div_eq_mul_inv,mul_inv] at g ⊢ <;> linear_combination g

theorem collision.distinct (h : collision P Q R S) (ne : duo P Q ≠ duo R S) :
    ∃ i j, ∀ x y, probability P Q R S i j x y ≠ probability R S P Q i j x y := by
  obtain ⟨i,j,_,_,f⟩ := h.separates ne
  refine ⟨i,j,fun x y => sub_ne_zero.mp ?_⟩
  rw [f x y]
  exact div_ne_zero (by unfold sign;split <;> norm_num) (pow_ne_zero _ (by norm_num))

assert_kernel_only collision.four
assert_kernel_only collision.distinct
end
end TetraStereo.Clar.Physical
