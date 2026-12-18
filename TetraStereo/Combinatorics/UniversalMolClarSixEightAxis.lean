import TetraStereo.Combinatorics.UniversalMolClarSixEightReal

/-! # Arbitrary surviving imaginary anchors force a half-turn identity
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {P Q : ℂ[X]} {n l : ℕ} {D S : Finset ℂ}

theorem evaluate (P Q : ℂ[X]) (z : ℂ) :
    (P * Frame.turn Q - Q * Frame.turn P).eval z = secant P Q z (-z) := by
  simp only [secant,eval_sub,eval_mul,turn_eval]

theorem resonance (a : D ⊆ upright l) (b : n ≤ D.card) (h : Silent P Q D)
    (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n) : Resonant P Q := by
  let V := P * Frame.turn Q - Q * Frame.turn P
  have d : V.natDegree ≤ 2*n := by
    apply (natDegree_sub_le _ _).trans
    rw [two_mul]
    refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
    · rw [turn_degree]
      exact Nat.add_le_add p q
    rw [turn_degree]
    exact Nat.add_le_add q p
  have g (z : ℂ) (u : z ∈ D) : secant P Q z (-z) = 0 := by
    rw [←upright_neg (a u)]
    exact h _ u
  have j : Above D := fun _ i => upright_above l _ (a i)
  have t : V.natDegree < (insert (0 : ℂ) (doubled D)).card := by
    rw [card_insert_of_notMem j.zero,j.card]
    omega
  apply sub_eq_zero.mp
  apply zero_polynomial t
  intro z u
  rw [evaluate]
  rcases mem_insert.mp u with rfl|u
  · simp [secant,mul_comm]
  rcases mem_union.mp u with k|k
  · exact g z k
  obtain ⟨w,i,rfl⟩ := mem_image.mp k
  rw [upright_neg (a i),neg_neg]
  have v := g w i
  rw [secant] at v ⊢
  linear_combination -v

theorem again (r : Resonant P Q) (s : Silent P Q (S.image root)) :
    Silent P Q (folded n S) := by
  intro z t
  rcases mem_union.mp t with p|q
  · rw [upright_neg p,←evaluate,show P * Frame.turn Q = Q * Frame.turn P from r,
      sub_self,eval_zero]
  exact s z q

assert_kernel_only resonance
assert_kernel_only again
end
end TetraStereo.Clar.Six.Eight
