import TetraStereo.Combinatorics.UniversalMolClarPhysicalResponse

/-! # All opposite-sublattice edge contrasts of a binary collision

Equal computational columns force the doubled edges to coincide.
Every edge in just one union separates the normalized pure witnesses,
with the same absolute gap. The sign is fixed by the two X outcomes
and the union containing the tested edge.
-/
namespace TetraStereo.Clar.Physical
open Equiv Quantum Product Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {E : I → I → Prop} {P Q R S : Drawing E}

def used (P Q : Drawing E) (i j : I) := P.val i = j ∨ Q.val i = j

variable [DecidableEq I]

def mark (i j : I) : Bits I :=
  Sum.elim (fun a => decide (a = j)) (fun a => decide (a = i))

theorem mark_iff (i j : I) (P : Perm I) : fits P (mark i j) ↔ P i = j := by
  constructor
  · intro h
    simpa [mark] using h i
  · intro h k
    simp [mark,←h,P.injective.eq_iff]

variable [Fintype I]

theorem at_mark (P Q : Drawing E) (i j : I) :
    Columns.entry (duo P Q) (mark i j) =
      if P.val i = j ∧ Q.val i = j then 1 else 0 := by
  rw [←Columns.corner,←Columns.factor P.val Q.val _ rfl,map_mul,eval_dimer,eval_dimer,
    mark_iff,mark_iff]
  split_ifs <;> simp_all

theorem collision.doubled (h : collision P Q R S) (i j : I) :
    (P.val i = j ∧ Q.val i = j) ↔ (R.val i = j ∧ S.val i = j) := by
  have g := congrFun h (mark i j)
  rw [at_mark,at_mark] at g
  split_ifs at g <;> simp_all
  tauto

theorem collision.fresh (h : collision P Q R S) (ne : duo P Q ≠ duo R S) :
    ∃ i j, used P Q i j ∧ ¬used R S i j := by
  by_contra! m
  apply ne
  apply Subtype.ext
  funext i
  apply Sym2.eq_iff.mpr
  have a := m i (P.val i) (Or.inl rfl)
  have b := m i (Q.val i) (Or.inr rfl)
  have d := h.doubled i (P.val i)
  unfold used at a b
  change (P.val i = R.val i ∧ Q.val i = S.val i) ∨ (P.val i = S.val i ∧ Q.val i = R.val i)
  grind

def sign (x y : Bool) : ℂ := if x = y then -1 else 1

omit [Fintype I] in
theorem product_factor (P Q : Drawing E) (i j : I) (x y : Bool) :
    edgeValue i j x y P.val * edgeValue i j x y Q.val =
      (1 + sign x y * (if used P Q i j then 1 else 0) +
        (1+sign x y)*(if P.val i = j ∧ Q.val i = j then 1 else 0))/4 := by
  by_cases a : P.val i = j <;> by_cases b : Q.val i = j <;> by_cases c : x = y <;>
    norm_num [edgeValue,used,sign,a,b,c]

theorem collision.contrast (h : collision P Q R S) (i j : I) (x y : Bool) :
    probability P Q R S i j x y - probability R S P Q i j x y =
      (sign x y / 2^(Fintype.card I+2)) *
        ((if used P Q i j then 1 else 0) - (if used R S i j then 1 else 0)) := by
  have d := h.doubled i j
  rw [difference,product_factor P Q,product_factor R S,pow_add]
  simp only [d,div_eq_mul_inv,mul_inv]
  ring

theorem collision.separates (h : collision P Q R S) (ne : duo P Q ≠ duo R S) :
    ∃ i j, used P Q i j ∧ ¬used R S i j ∧ ∀ x y,
      probability P Q R S i j x y - probability R S P Q i j x y =
        sign x y / 2^(Fintype.card I+2) := by
  obtain ⟨i,j,a,b⟩ := h.fresh ne
  exact ⟨i,j,a,b,fun x y => by rw [h.contrast,if_pos a,if_neg b,sub_zero,mul_one]⟩

assert_kernel_only collision.doubled
assert_kernel_only collision.fresh
assert_kernel_only collision.contrast
assert_kernel_only collision.separates
end
end TetraStereo.Clar.Physical
