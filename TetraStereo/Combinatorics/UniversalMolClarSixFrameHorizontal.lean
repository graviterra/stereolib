import TetraStereo.Combinatorics.UniversalMolClarSixFrameSurvivors

/-! # A parallel line detects independent complex pairs at any 2k−1 positions
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Complex
variable {P Q : ℂ[X]} {n : ℕ} {T : Finset ℂ}

def diff (P Q : ℂ[X]) := dropAt I P Q - dropAt I Q P

theorem diff_eval (P Q : ℂ[X]) (z : ℂ) :
    (diff P Q).eval z = secant P Q (z+I) (z-I) := by
  simp only [diff,dropAt,eval_sub,eval_mul,taylor_eval,secant]
  rw [sub_eq_add_neg z I]
  ring

theorem step {z c : ℂ} (e : secant P Q (z+I+I) z = 0)
    (v : Q.eval z ≠ 0) (u : P.eval z = c * Q.eval z) :
    P.eval (z+I+I) = c * Q.eval (z+I+I) := by
  apply mul_right_cancel₀ v
  rw [secant,u] at e
  rw [sub_eq_zero.mp e]
  ring

theorem Free.diff (h : Free P Q) : Frame.diff P Q ≠ 0 := by
  intro d
  have t (z : ℂ) : secant P Q (z+I+I) z = 0 := by
    have e := diff_eval P Q (z+I)
    rw [d,eval_zero,add_sub_cancel_right] at e
    exact e.symm
  obtain ⟨x,v⟩ := vertical h.nonzero.2
  let c := P.eval (x:ℂ) / Q.eval (x:ℂ)
  have a (i : ℕ) : P.eval (rung x i) = c * Q.eval (rung x i) := by
    induction i with
    | zero =>
      have u : Q.eval (x:ℂ) ≠ 0 := v _ rfl
      simp [rung,c,div_mul_cancel₀ _ u]
    | succ i ih =>
      rw [show rung x (i+1) = rung x i + I + I by simp only [rung,Nat.cast_add,Nat.cast_one]; ring]
      exact step (t _) (v _ (rung_re x i)) ih
  have e : P = C c * Q := by
    apply P.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (rung_inj x)).mono
    rintro _ ⟨i,rfl⟩
    change _ = Polynomial.eval _ (C c * Q)
    rw [eval_mul,eval_C,a]
  exact one_ne_zero (h.relation (a := 1) (b := c) (by rw [map_one,one_mul,e])).1

theorem horizontal (t : ∀ z ∈ T, z.im = 1) (h : 2*n ≤ T.card+1) : EmptySection n T := by
  intro P Q p q f s
  have v := f.positive p q
  have d : (diff P Q).natDegree ≤ 2*(n-1) := by
    apply (natDegree_sub_le _ _).trans
    apply max_le <;> apply drop_degree <;> omega
  have i : Function.Injective (fun z : ℂ => z - I) := fun _ _ e => sub_left_inj.mp e
  apply f.diff
  apply zero_polynomial (S := T.image (fun z : ℂ => z-I))
  · rw [card_image_of_injective _ i]; omega
  intro z a
  obtain ⟨w,m,rfl⟩ := mem_image.mp a
  have e : w-I-I = conj w := by
    apply Complex.ext <;> simp [t w m]
  rw [diff_eval,sub_add_cancel,e]
  exact s _ m

assert_kernel_only horizontal
end
end TetraStereo.Clar.Six.Frame
