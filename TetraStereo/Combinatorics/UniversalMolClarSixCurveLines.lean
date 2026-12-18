import TetraStereo.Combinatorics.UniversalMolClarSixCurveShift

/-! # Interpolation on two parallel lines with a two-sample saving
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Polynomial
variable {P Q : ℂ[X]} {n : ℕ}

def mate (P : ℂ[X]) : ℂ[X] := P.map (starRingEnd ℂ)

def axis (P : ℂ[X]) := P * mate P

def level (P : ℂ[X]) :=
  Polynomial.taylor Complex.I P * Polynomial.taylor (-Complex.I) (mate P)

theorem mate_eval (P : ℂ[X]) (z : ℂ) : (mate P).eval z = conj (P.eval (conj z)) := by
  rw [mate,eval_map]
  simpa using (Polynomial.eval₂_at_apply (p := P) (starRingEnd ℂ) (conj z))

theorem mate_degree (P : ℂ[X]) : (mate P).natDegree ≤ P.natDegree :=
  Polynomial.natDegree_map_le

theorem axis_eval (P : ℂ[X]) (z : ℂ) :
    (axis P).eval z = P.eval z * conj (P.eval (conj z)) := by
  rw [axis,eval_mul,mate_eval]

theorem level_eval (P : ℂ[X]) (z : ℂ) :
    (level P).eval z =
      P.eval (z + Complex.I) * conj (P.eval (conj z + Complex.I)) := by
  simp [level,taylor_eval,mate_eval]

theorem axis_real (P : ℂ[X]) (x : ℝ) :
    (axis P).eval (x : ℂ) = (Complex.normSq (P.eval x) : ℂ) := by
  rw [axis_eval,Complex.conj_ofReal,Complex.normSq_eq_conj_mul_self,mul_comm]

theorem level_real (P : ℂ[X]) (x : ℝ) :
    (level P).eval (x : ℂ) = (Complex.normSq (P.eval (x + Complex.I)) : ℂ) := by
  rw [level_eval,Complex.conj_ofReal,Complex.normSq_eq_conj_mul_self,mul_comm]

theorem axis_degree (p : P.natDegree ≤ n+1) : (axis P).natDegree ≤ 2*n+2 := by
  refine natDegree_mul_le.trans ?_
  have := mate_degree P
  omega

theorem level_degree (p : P.natDegree ≤ n+1) : (level P - axis P).natDegree ≤ 2*n :=
  drop_degree _ p ((mate_degree P).trans p)

theorem interpolate {m : ℕ} {u : Fin m → ℝ} (h : Function.Injective u)
    (v : ∀ j, P.eval (u j : ℂ) = Q.eval (u j : ℂ))
    (p : P.natDegree < m) (q : Q.natDegree < m) : P = Q :=
  Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q (Complex.ofReal_injective.comp h)
    v (by rw [Fintype.card_fin];exact max_lt p q)

theorem lines (p : P.natDegree ≤ n+1) (q : Q.natDegree ≤ n+1)
    {u : Fin (2*n+3) → ℝ} {v : Fin (2*n+1) → ℝ} (a : Function.Injective u)
    (b : Function.Injective v)
    (h : ∀ j, Complex.normSq (P.eval (u j)) = Complex.normSq (Q.eval (u j)))
    (g : ∀ j, Complex.normSq (P.eval (v j + Complex.I)) =
      Complex.normSq (Q.eval (v j + Complex.I))) :
    axis P = axis Q ∧ level P = level Q := by
  have z := interpolate (P := axis P) (Q := axis Q) a (fun j => by rw [axis_real,axis_real,h])
    (Nat.lt_succ_of_le (axis_degree p)) (Nat.lt_succ_of_le (axis_degree q))
  have k := interpolate (P := level P - axis P) (Q := level Q - axis Q) b
    (fun j => by rw [eval_sub,eval_sub,level_real,level_real,g,z])
    (Nat.lt_succ_of_le (level_degree p)) (Nat.lt_succ_of_le (level_degree q))
  rw [z] at k
  exact ⟨z,sub_left_inj.mp k⟩

assert_kernel_only lines
end
end TetraStereo.Clar.Six.Curve
