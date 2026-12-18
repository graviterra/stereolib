import TetraStereo.Combinatorics.UniversalMolClarSixEightRecover

/-! # Real Plücker coordinates in degree at most three
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q : ℂ[X]} {i j k : ℕ}

def w (P Q : ℂ[X]) (i j : ℕ) : ℝ := (minor P Q i j).re

structure Plane (k : ℕ) (a b c d e f : ℝ) : Prop where
  live : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)
  plucker : a*f - b*e + c*d = 0
  small : k ≤ 2 → c = 0 ∧ e = 0 ∧ f = 0
  tiny : k ≤ 1 → b = 0 ∧ d = 0

theorem w_cast (t : Reflect P) (s : Reflect Q) (i j : ℕ) :
    (w P Q i j : ℂ) = minor P Q i j :=
  Complex.conj_eq_iff_re.mp (reflected_minor t s _ _)

theorem w_zero (p : P.natDegree ≤ k) (q : Q.natDegree ≤ k) (h : k < j) :
    w P Q i j = 0 := by
  simp [w,minor,coeff_eq_zero_of_natDegree_lt (p.trans_lt h),
    coeff_eq_zero_of_natDegree_lt (q.trans_lt h)]

theorem w_skew (P Q : ℂ[X]) (i j : ℕ) : w P Q i j = -w P Q j i := by
  rw [w,w,show minor P Q i j = -minor P Q j i from by unfold minor;ring,Complex.neg_re]

theorem plane (h : k ≤ 3) (p : P.natDegree ≤ k) (q : Q.natDegree ≤ k)
    (t : Reflect P) (s : Reflect Q) (g : Free P Q) :
    Plane k (w P Q 0 1) (w P Q 0 2) (w P Q 0 3) (w P Q 1 2)
      (w P Q 1 3) (w P Q 2 3) := by
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    obtain ⟨i,j,m⟩ := g
    have u := index_bound p q m
    have r (i j : ℕ) (l : i < j) (v : j ≤ 3) : w P Q i j = 0 := by
      have x : i ≤ 2 := by omega
      interval_cases i <;> interval_cases j <;> assumption
    have y : w P Q i j = 0 := by
      rcases lt_trichotomy i j with a|a|a
      · exact r i j a (by omega)
      · subst j
        simp [w,minor,mul_comm]
      rw [w_skew,r _ _ a (by omega),neg_zero]
    exact m (by rw [←w_cast t s,y,Complex.ofReal_zero])
  · apply Complex.ofReal_injective
    simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_zero,w_cast t s,minor]
    ring
  · intro l
    exact ⟨w_zero p q (by omega),w_zero p q (by omega),w_zero p q (by omega)⟩
  intro l
  exact ⟨w_zero p q (by omega),w_zero p q (by omega)⟩

assert_kernel_only plane
end
end TetraStereo.Clar.Six.Eight
