import TetraStereo.Combinatorics.UniversalMolClarSixEightLift

/-! # A flexible set resolves every common-factor ambiguity
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {m : ℕ} {S : Finset ℂ} {P Q : ℂ[X]}

theorem Flexible.detect (w : Flexible m S) (p : P.natDegree ≤ m)
    (e : axis P = axis Q) (b : Agree P Q S) : ¬Free P Q := by
  intro f
  obtain ⟨H,A,B,rfl,rfl,c,_⟩ := f.factor
  have h := left_ne_zero_of_mul f.nonzero.1
  obtain ⟨T,u,r,a⟩ := b.cancel h
  have d := axis_cancel h e
  rw [natDegree_mul h (right_ne_zero_of_mul f.nonzero.1)] at p
  have t := w A.natDegree T u (by omega)
  exact t.detect f.cancel d c le_rfl fun i j => secant_zero d (a i j)

theorem Flexible.recover (w : Flexible m S) (p : P.natDegree ≤ m)
    (e : axis P = axis Q) (b : Agree P Q S) : ∃ c : ℂ, Complex.normSq c = 1 ∧ P = C c * Q := by
  by_cases u : Q = 0
  · subst Q
    exact ⟨1,map_one _,by rw [axis_zero e,mul_zero]⟩
  obtain ⟨c,t⟩ := proportional_left (w.detect p e b) u
  obtain ⟨x,g⟩ := vertical u
  have v := common_axis e x
  rw [t,eval_mul,eval_C,map_mul] at v
  exact ⟨c,mul_right_cancel₀ (Complex.normSq_eq_zero.not.mpr (g _ rfl))
    (v.trans (one_mul _).symm),t⟩

theorem Flexible.univariate (w : Flexible m S) {f g : ℂ → ℂ} (p : Low f (m+1)) (q : Low g (m+1))
    (a : ∀ j : Fin (2*m+1), Complex.normSq (f (base j)) = Complex.normSq (g (base j)))
    (b : ∀ z ∈ S, Complex.normSq (f z) = Complex.normSq (g z)) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ z, f z = c * g z := by
  obtain ⟨P,u,t⟩ := p
  obtain ⟨Q,v,y⟩ := q
  have r {U : ℂ[X]} (l : U.natDegree < m+1) : (axis U).natDegree < 2*m+1 := by
    refine natDegree_mul_le.trans_lt ?_
    have h := mate_degree U
    omega
  have e : axis P = axis Q :=
    interpolate (point_inj _) (fun j => by
      rw [axis_real,axis_real,t,y]
      exact congrArg Complex.ofReal (a j)) (r u) (r v)
  obtain ⟨c,h,d⟩ := w.recover (Nat.le_of_lt_succ u) e
    (fun z k => by rw [t,y];exact b z k)
  exact ⟨c,h,fun z => by rw [←t,←y,d,eval_mul,eval_C]⟩

assert_kernel_only Flexible.univariate
end
end TetraStereo.Clar.Six.Eight
