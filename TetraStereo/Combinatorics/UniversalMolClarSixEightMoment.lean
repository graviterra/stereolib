import TetraStereo.Combinatorics.UniversalMolClarSixEightTower

/-! # Rank-one complex phase retrieval with moments
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {m n : ℕ} {S : Finset ℂ}

def moment (n : ℕ) (z : ℂ) (i : Fin n) := conj (z^i.val)

def innerValue (a x : Fin n → ℂ) := ∑ i, conj (a i) * x i

def Recovers (V : Fin m → Fin n → ℂ) :=
  ∀ x y, (∀ i, Complex.normSq (innerValue (V i) x) = Complex.normSq (innerValue (V i) y)) →
    ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y

def morph (x : Fin (m+1) → ℂ) : ℂ[X] := ∑ i, C (x i) * X^i.val

theorem morph_eval (x : Fin (m+1) → ℂ) (z : ℂ) :
    (morph x).eval z = innerValue (moment (m+1) z) x := by
  simp only [morph,innerValue,moment,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,
    starRingEnd_self_apply,mul_comm]

theorem morph_low (x : Fin (m+1) → ℂ) :
    Low (fun z => innerValue (moment (m+1) z) x) (m+1) := by
  refine ⟨morph x,Nat.lt_succ_of_le ?_,morph_eval _⟩
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

theorem morph_coeff (x : Fin (m+1) → ℂ) (i : Fin (m+1)) :
    (morph x).coeff i.val = x i := by
  rw [morph,finset_sum_coeff,sum_eq_single i]
  · simp [coeff_C_mul,coeff_X_pow]
  · intro j _ h
    simp [coeff_C_mul,coeff_X_pow,show i.val ≠ j.val from fun e => h (Fin.ext e.symm)]
  simp

theorem moments {x y : Fin (m+1) → ℂ} (w : Flexible m S)
    (a : ∀ j : Fin (2*m+1), Complex.normSq (innerValue (moment (m+1) (base j)) x) =
       Complex.normSq (innerValue (moment (m+1) (base j)) y))
    (b : ∀ z ∈ S, Complex.normSq (innerValue (moment (m+1) z) x) =
       Complex.normSq (innerValue (moment (m+1) z) y)) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y := by
  obtain ⟨c,e,t⟩ := w.univariate (morph_low x) (morph_low y) a b
  have h : morph x = C c * morph y := Polynomial.funext fun z => by
    rw [eval_mul,eval_C,morph_eval,morph_eval]; exact t z
  refine ⟨c,e,?_⟩
  funext i
  rw [←morph_coeff x i,h,coeff_C_mul,morph_coeff]
  rfl

assert_kernel_only moments
end
end TetraStereo.Clar.Six.Eight
