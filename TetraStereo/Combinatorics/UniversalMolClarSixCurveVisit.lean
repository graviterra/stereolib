import TetraStereo.Combinatorics.UniversalMolClarSixCurveSharp

/-! # Degree minimality and coordinates at any n distinct points
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  {A : V →ₗ[ℂ] ℂ → ℂ} {n : ℕ} {t : Fin n → ℂ}

def visit (A : V →ₗ[ℂ] ℂ → ℂ) (t : Fin n → ℂ) : V →ₗ[ℂ] Fin n → ℂ where
  toFun x i := A x (t i)
  map_add' x y := by funext; simp
  map_smul' c x := by funext; simp

theorem Low.unique {f g : ℂ → ℂ} (a : Low f n) (b : Low g n)
    (i : Function.Injective t) (c : ∀ j, f (t j) = g (t j)) : f = g := by
  obtain ⟨P,p,v⟩ := a
  obtain ⟨Q,q,w⟩ := b
  have d := Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q i
    (fun j => by rw [v,w,c]) (by rw [Fintype.card_fin]; exact max_lt p q)
  funext z
  rw [←v,d,w]

theorem visit_inj (a : Function.Injective A) (b : ∀ x, Low (A x) n)
    (i : Function.Injective t) : Function.Injective (visit A t) := by
  intro x y h
  exact a ((b x).unique (b y) i (congrFun h))

def ticks (n : ℕ) (j : Fin n) : ℂ := j.val

theorem ticks_inj (n : ℕ) : Function.Injective (ticks n) :=
  (Nat.cast_injective (R := ℂ)).comp Fin.val_injective

theorem cost_floor (a : Function.Injective A) (b : ∀ x, Low (A x) n) :
    Module.finrank ℂ V ≤ n := by
  have e := finrank_le_finrank_of_injective (visit_inj a b (ticks_inj n))
  rwa [Module.finrank_pi,Fintype.card_fin] at e

variable [FiniteDimensional ℂ V]

theorem visit_bij (a : Function.Injective A) (b : ∀ x, Low (A x) n)
    (q : Module.finrank ℂ V = n) (i : Function.Injective t) :
    Function.Bijective (visit A t) := by
  have v := visit_inj a b i
  exact ⟨v,(injective_iff_surjective_of_finrank_eq_finrank
    (by rw [q,Module.finrank_pi,Fintype.card_fin])).mp v⟩

theorem realize (a : Function.Injective A) (b : ∀ x, Low (A x) n)
    (q : Module.finrank ℂ V = n) {f : ℂ → ℂ} (h : Low f n) :
    ∃ x, A x = f := by
  obtain ⟨x,e⟩ := (visit_bij a b q (ticks_inj n)).2 (f ∘ ticks n)
  exact ⟨x,(b x).unique h (ticks_inj n) (congrFun e)⟩

assert_kernel_only cost_floor
assert_kernel_only visit_bij
assert_kernel_only realize
end
end TetraStereo.Clar.Six.Curve
