import TetraStereo.Combinatorics.UniversalMolClarSixBetheReflect

/-! # Interpolation at the origin and conjugate pairs of Bethe roots
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Complex
variable {a : ℕ} {P Q : ℂ[X]} {y : Fin a → ℝ}

def sample (y : Fin a → ℝ) : Option (Fin a ⊕ Fin a) → ℂ
  | none => 0
  | some (.inl i) => (y i : ℂ) + I
  | some (.inr i) => (y i : ℂ) - I

theorem sample_inj (s : Function.Injective y) : Function.Injective (sample y) := by
  rintro (_ | (i|i)) (_ | (j|j)) h <;>
    have e := congrArg Complex.im h <;>
    have r := congrArg Complex.re h <;>
    simp [sample] at e r ⊢ <;> try norm_num at e
  all_goals exact s r

theorem unique (s : Function.Injective y) (p : Reflect P) (q : Reflect Q)
    (u : P.natDegree ≤ 2*a) (v : Q.natDegree ≤ 2*a) (e : P.eval 0 = Q.eval 0)
    (r : ∀ i, P.eval (y i + I) = Q.eval (y i + I)) : P = Q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q (sample_inj s)
  · rintro (_ | (i|i))
    · exact e
    · exact r i
    have k := congrArg (starRingEnd ℂ) (r i)
    rw [p,q] at k
    simpa [sample,sub_eq_add_neg] using k
  rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
  omega

theorem origin (p : Reflect P) (q : Reflect Q) (h : Q.eval 0 ≠ 0) :
    ∃ c : ℝ, P.eval 0 = (C (c : ℂ) * Q).eval 0 := by
  let b := P.eval 0 / Q.eval 0
  have e : conj b = b := by simp [b,p 0,q 0]
  exact ⟨b.re,by rw [eval_mul,eval_C,Complex.conj_eq_iff_re.mp e,div_mul_cancel₀ _ h]⟩

assert_kernel_only unique
assert_kernel_only origin
end
end TetraStereo.Clar.Six.Bethe
