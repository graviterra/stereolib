import TetraStereo.Combinatorics.UniversalMolClarPhysicalTwist

/-! # Detecting a setting from one asymmetric twisted word -/
namespace TetraStereo.Clar.Physical
open Finset Quantum Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {E : I → I → Prop} {P Q R S : Drawing E}
  {i j : Sites I} {x y : Bits I}

theorem visits_zero (P Q : Drawing E) (x y : Bits I) :
    visits P Q x y = 0 ↔
    ¬(Star.accepts P.val x ∧ Star.accepts Q.val y) ∧
    ¬(Star.accepts P.val y ∧ Star.accepts Q.val x) := by
  simp only [visits,bit,Star.accepts]
  split_ifs <;> simp_all

variable [DecidableEq I]

def Isolated (P Q R S : Drawing E) (i j : Sites I) (x : Bits I) :=
  Twist P Q i j x ∧ ¬Twist R S i j x ∧ ¬Twist R S i j (turn i j x)

theorem absent (P Q : Drawing E) (i j : Sites I) (x : Bits I) :
    visits P Q x (turn i j x) = 0 ↔ ¬Twist P Q i j x ∧ ¬Twist P Q i j (turn i j x) := by
  rw [visits_zero,Twist,Twist,turn_twice]

theorem isolate (p : visits P Q x (turn i j x) ≠ 0)
    (q : visits R S x (turn i j x) = 0) : ∃ x, Isolated P Q R S i j x := by
  have k := (absent ..).mp q
  by_cases a : Twist P Q i j x
  · exact ⟨x,a,k⟩
  have b : Twist P Q i j (turn i j x) := by_contra fun n => p ((absent ..).mpr ⟨a,n⟩)
  exact ⟨turn i j x,b,k.2,by rw [turn_twice];exact k.1⟩

variable [Fintype I]

omit [DecidableEq I] in
theorem collision.visits_ne (h : collision P Q R S)
    (k : visits P Q x y ≠ visits R S x y) :
    (visits P Q x y ≠ 0 ∧ visits R S x y = 0) ∨
    (visits R S x y ≠ 0 ∧ visits P Q x y = 0) := by
  have a := bit_pair (binary P x) (binary Q x) (binary P y) (binary Q y)
  have b := bit_pair (binary R x) (binary S x) (binary R y) (binary S y)
  rw [h.bits,h.bits] at a
  unfold visits at k ⊢
  by_cases p : bit R x * bit S x = 1 ∧ bit R y * bit S y = 1
  · rw [if_pos p] at a b
    exact False.elim (k (a.trans b.symm))
  rw [if_neg p] at a b
  rcases a with a|a <;> rcases b with b|b <;> simp_all

theorem collision.isolation (f : collision P Q R S) (h : i ≠ j)
    (k : variation (vector (state P Q R S)) (vector (state R S P Q)) (xmask i j) ≠ 0) :
    (∃ x, Isolated P Q R S i j x) ∨ (∃ x, Isolated R S P Q i j x) := by
  have e : ∃ x, visits P Q x (turn i j x) ≠ visits R S x (turn i j x) := by
    by_contra! d
    apply k
    rw [variation_eq h (balanced (drawn_state ..)) (balanced (drawn_state ..)) f.same]
    simp only [crossNorm,coherence_bits,d,sub_self,mul_zero,norm_zero,sum_const_zero,zero_div]
  obtain ⟨x,u⟩ := e
  rcases f.visits_ne u with ⟨p,q⟩|⟨p,q⟩
  · exact Or.inl (isolate p q)
  · exact Or.inr (isolate p q)

assert_kernel_only absent
assert_kernel_only collision.visits_ne
assert_kernel_only collision.isolation
end
end TetraStereo.Clar.Physical
