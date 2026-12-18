import TetraStereo.Combinatorics.UniversalMolClarSixCurveLadder

/-! # Phase retrieval from two lines of univariate evaluations
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Polynomial
variable {P Q : ℂ[X]} {n : ℕ}

theorem proportional (h : axis P = axis Q) (k : level P = level Q) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ P = C c * Q := by
  by_cases a : Q = 0
  · subst Q
    exact ⟨1,map_one _,by rw [axis_zero h,mul_zero]⟩
  obtain ⟨x,u⟩ := vertical a
  let c := P.eval (x : ℂ) / Q.eval (x : ℂ)
  have v : Q.eval (x : ℂ) ≠ 0 := u _ rfl
  have m : P.eval (x : ℂ) = c * Q.eval (x : ℂ) := (div_mul_cancel₀ _ v).symm
  refine ⟨c,?_,?_⟩
  · unfold c
    rw [Complex.normSq_div,common_axis h]
    exact div_self (Complex.normSq_eq_zero.not.mpr v)
  apply P.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (rung_inj x)).mono
  rintro _ ⟨i,rfl⟩
  change _ = Polynomial.eval _ (C c * Q)
  rw [eval_mul,eval_C]
  exact ascend h k u m i

def point (j : ℕ) : ℝ := -((j : ℝ) + 1)

theorem negative (j : ℕ) : point j < 0 := neg_neg_of_pos (by positivity)

theorem point_inj (n : ℕ) : Function.Injective (fun j : Fin n => point j.val) := by
  intro i j h
  apply Fin.ext
  simpa [point] using h

def base (j : ℕ) : ℂ := point j
def extra (j : ℕ) : ℂ := (point j : ℂ) + Complex.I

theorem base_neg (j : ℕ) : (base j).re < 0 := negative j
theorem extra_neg (j : ℕ) : (extra j).re < 0 := by simpa [extra] using negative j

theorem parallel {f g : ℂ → ℂ} (p : Low f n) (q : Low g n) (d : 2 ≤ n)
    (a : ∀ j : Fin (2*n-1), Complex.normSq (f (base j)) = Complex.normSq (g (base j)))
    (b : ∀ j : Fin (2*n-3), Complex.normSq (f (extra j)) = Complex.normSq (g (extra j))) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ z, f z = c * g z := by
  obtain ⟨U,m,s⟩ := p
  obtain ⟨V,t,y⟩ := q
  have h : U.natDegree ≤ n-2+1 := by omega
  have k : V.natDegree ≤ n-2+1 := by omega
  rw [show 2*n-1 = 2*(n-2)+3 by omega] at a
  rw [show 2*n-3 = 2*(n-2)+1 by omega] at b
  have e := lines h k (point_inj _) (point_inj _)
    (fun j => by rw [s,y];exact a j) (fun j => by rw [s,y];exact b j)
  obtain ⟨c,r,v⟩ := proportional e.1 e.2
  exact ⟨c,r,fun z => by rw [←s,←y,v,eval_mul,eval_C]⟩

assert_kernel_only proportional
assert_kernel_only parallel
end
end TetraStereo.Clar.Six.Curve
