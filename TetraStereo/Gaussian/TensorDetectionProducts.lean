import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Graviterra — which product statistics does one order determine?

An observation space is a real linear subspace of functions on the
parameter set. If each coordinate is a linear combination of quadratic
monomials, observing one positive order supplies every smaller positive
order. With known mass this includes products of affine coordinates.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open Set
universe u v w
variable {Ω : Type u} {J : Type v} {A : Type w} {m n : ℕ}
  {G : J → Ω → ℝ} {P : Submodule ℝ (Ω → ℝ)}

def Products (G : J → Ω → ℝ) (P : Submodule ℝ (Ω → ℝ)) (n : ℕ) : Prop :=
  ∀ a : Fin n → J, (∏ i, G (a i)) ∈ P

def affine (G : J → Ω → ℝ) : Submodule ℝ (Ω → ℝ) := Submodule.span ℝ (insert 1 (range G))

def Expanded (G : J → Ω → ℝ) : Prop :=
  ∀ j, G j ∈ Submodule.span ℝ (range (fun p : J × J => G p.1 * G p.2))

def residual (P : Submodule ℝ (Ω → ℝ)) (g : Ω → ℝ) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | f * g ∈ P}
  zero_mem' := by rw [mem_setOf_eq,zero_mul]; exact P.zero_mem
  add_mem' := by
    intro f h hf hh
    rw [mem_setOf_eq,add_mul]
    exact P.add_mem hf hh
  smul_mem' := by
    intro c f hf
    rw [mem_setOf_eq,smul_mul_assoc]
    exact P.smul_mem c hf

theorem products_succ :
    Products G P (n+1) ↔ ∀ j (a : Fin n → J), G j * ∏ i, G (a i) ∈ P := by
  constructor
  · intro h j a
    simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] using h (Fin.cons j a)
  intro h a
  rw [Fin.prod_univ_succ]
  exact h _ (fun i => a i.succ)

theorem Products.lower (h : Products G P (n+2)) (quad : Expanded G) :
    Products G P (n+1) := by
  apply products_succ.mpr
  intro j a
  have le : Submodule.span ℝ (range (fun p : J × J => G p.1 * G p.2)) ≤
      residual P (∏ i, G (a i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨r,s⟩,rfl⟩
    change G r * G s * ∏ i, G (a i) ∈ P
    rw [mul_assoc]
    simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] using
      (products_succ.mp h r (Fin.cons s a))
  exact le (quad j)

theorem Products.down (h : Products G P n) (mass : (1 : Ω → ℝ) ∈ P)
    (quad : Expanded G) (le : m ≤ n) : Products G P m := by
  induction n, le using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    apply ih
    cases k with
    | zero => intro a; simpa using mass
    | succ k => exact h.lower quad

theorem affine_step (h : Products G P n) (k : Products G P (n+1))
    {f : Ω → ℝ} (hf : f ∈ affine G) : Products G (residual P f) n := by
  intro a
  have le : affine G ≤ residual P (∏ i, G (a i)) := by
    apply Submodule.span_le.mpr
    rintro _ (rfl|⟨j,rfl⟩)
    · change 1 * (∏ i, G (a i)) ∈ P
      rw [one_mul]
      exact h a
    exact products_succ.mp k j a
  change (∏ i, G (a i)) * f ∈ P
  rw [mul_comm]
  exact le hf

theorem tests {D : A → Ω → ℝ} (hd : ∀ a, D a ∈ affine G) (s : Finset A)
    (h : ∀ k ≤ s.card, Products G P k) : (∏ a ∈ s, D a) ∈ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    rw [Finset.prod_empty]
    simpa using h 0 (Nat.zero_le _) Fin.elim0
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    rw [Finset.prod_insert ha,mul_comm]
    apply ih (P := residual P (D a))
    intro k hk
    exact affine_step (h k (by omega)) (h (k+1) (by omega)) (hd a)

theorem Products.tests {D : A → Ω → ℝ} (h : Products G P n) (mass : (1 : Ω → ℝ) ∈ P)
    (quad : Expanded G) (hd : ∀ a, D a ∈ affine G) (s : Finset A) (le : s.card ≤ n) :
    (∏ a ∈ s, D a) ∈ P :=
  Law.tests hd s (fun _ hk => h.down mass quad (hk.trans le))

end Graviterra.TensorDetection.Law

#print axioms Graviterra.TensorDetection.Law.Products.lower
#print axioms Graviterra.TensorDetection.Law.Products.down
#print axioms Graviterra.TensorDetection.Law.Products.tests
