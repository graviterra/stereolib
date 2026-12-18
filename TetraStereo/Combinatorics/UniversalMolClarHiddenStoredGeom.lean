import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredFuture

/-! # Bounds on the unnormalized continuation discount -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {V Z R : Type*} [Fintype V] [DecidableEq V] [Fintype Z] (g : Game V Z R)
  {A B : V → Bool} {F G : V → Z → R} {y : V → Z} {pad : Z} {k : ℕ}

theorem sum_geom {K : Type*} (E : Finset K) {P Q : K → ℝ}
    (p : ∀ z ∈ E, 0 ≤ P z) (q : ∀ z ∈ E, 0 ≤ Q z) :
    (∑ z ∈ E, geom (P z) (Q z)) ≤ geom (∑ z ∈ E, P z) (∑ z ∈ E, Q z) := by
  apply le_of_sq_le_sq _ (geom_ge _ _)
  have e (A : K → ℝ) (h : ∀ z ∈ E, 0 ≤ A z) :
      ∑ z ∈ E, Real.sqrt (A z)^2 = ∑ z ∈ E, A z :=
    sum_congr rfl fun z hz => Real.sq_sqrt (h z hz)
  have m := sum_mul_sq_le_sq_mul_sq E (fun z => Real.sqrt (P z)) (fun z => Real.sqrt (Q z))
  rw [e P p,e Q q] at m
  unfold geom
  rw [mul_pow,Real.sq_sqrt (sum_nonneg p),Real.sq_sqrt (sum_nonneg q)]
  exact m

theorem Game.future_upper (k : ℕ) (pad : Z) (A : V → Bool) (y : V → Z) (f : g.ok F) :
    g.future k pad A F y ≤ geom (g.mass false pad A F y) (g.mass true pad A F y) :=
  (g.future_le (A := A) (Node.fill (k+1) pad y f (by simp))).trans
    (sum_geom _ (fun z _ => (g.probability false F f).1 z)
      (fun z _ => (g.probability true F f).1 z))

theorem Game.future_start (k : ℕ) (pad : Z) (y : V → Z) (f : g.ok F) :
    (1-g.δ)*g.mass false pad (fun _ => false) F y ≤
      g.future k pad (fun _ => false) F y := by
  rw [g.empty_mass false pad y f]
  by_cases e : y = (fun _ => pad)
  · subst y
    rw [if_pos rfl,mul_one]
    apply le_csInf (g.possible _ _ _ _ f)
    rintro _ ⟨H,h,rfl⟩
    rw [subtotal,root_segment]
    exact g.floor _ H ⟨pad,F,f,h⟩
  rw [if_neg e,mul_zero]
  exact g.future_ge _ _ _ _ f

assert_kernel_only sum_geom
assert_kernel_only Game.future_upper
assert_kernel_only Game.future_start

end Stored

end
end TetraStereo.Clar.Hidden
