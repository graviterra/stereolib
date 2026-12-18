import TetraStereo.Combinatorics.UniversalMolClarSixFrameRoots

/-! # A half-turn identity from a finite imaginary sublist
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {P Q : ℂ[X]} {n : ℕ} {S : Finset ℂ}

def folded (n : ℕ) (S : Finset ℂ) := upright n ∪ S.image root

theorem folded_count (n : ℕ) (h : Above S) : (folded n S).card = n + S.card := by
  rw [folded,card_union_of_disjoint (upright_disjoint n h),upright_card,
    card_image_of_injective _ root_inj]

theorem folded_above (n : ℕ) (h : Above S) : Above (folded n S) := by
  intro z e
  rcases mem_union.mp e with u|u
  · exact upright_above n _ u
  obtain ⟨x,m,rfl⟩ := mem_image.mp u
  exact root_above (h _ m)

theorem Silent.resonant (h : Silent P Q (folded n S))
    (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n) : Resonant P Q := by
  let D := P * turn Q - Q * turn P
  have e (z : ℂ) : D.eval z = secant P Q z (-z) := by
    simp only [D,secant,eval_sub,eval_mul,turn_eval]
  have d : D.natDegree ≤ 2*n := by
    apply (natDegree_sub_le _ _).trans
    rw [two_mul]
    refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
    · rw [turn_degree]
      exact Nat.add_le_add p q
    rw [turn_degree]
    exact Nat.add_le_add q p
  have g (z : ℂ) (u : z ∈ upright n) : secant P Q z (-z) = 0 := by
    rw [←upright_neg u]
    exact h _ (mem_union_left _ u)
  have a := upright_above n
  have t : D.natDegree < (insert (0 : ℂ) (doubled (upright n))).card := by
    rw [card_insert_of_notMem a.zero,a.card,upright_card]
    omega
  apply sub_eq_zero.mp
  apply zero_polynomial t
  intro z u
  rw [e]
  rcases mem_insert.mp u with rfl|u
  · simp [secant,mul_comm]
  rcases mem_union.mp u with k|k
  · exact g z k
  obtain ⟨w,l,rfl⟩ := mem_image.mp k
  rw [upright_neg l,neg_neg]
  have v := g w l
  rw [secant] at v ⊢
  linear_combination -v

assert_kernel_only Silent.resonant
end
end TetraStereo.Clar.Six.Frame
