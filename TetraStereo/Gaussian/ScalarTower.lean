import TetraStereo.Gaussian.ScalarDensity
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Abel

/-!
# Graviterra — resolvents and independent iterates

The hypotheses describe arbitrarily thin bases p, a fixed shift s and an
orbit independent on p for each prescribed tower. The lower bound
on the size of the union of the levels is 1/2 for the unary version.
The module construction of the towers in the Gaussian geometry is separate.
-/

noncomputable section
namespace Graviterra.ScalarTower

open Function Finset
open Graviterra.ScalarDensity

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]
variable (U : Module.End A V) (s : A)

/-- This is an additive map even when left multiplication by s is not A-linear. -/
def difference : V →+ V where
  toFun x := U x - s • x
  map_zero' := by simp
  map_add' x y := by simp only [map_add, smul_add]; abel

def tower (n : ℕ) (w : V) : V :=
  ∑ i ∈ range n, (s ^ (n - 1 - i)) • ((U ^ i) w)

lemma tower_succ (n : ℕ) (w : V) :
    tower U s (n + 1) w = s • tower U s n w + (U ^ n) w := by
  unfold tower
  rw [sum_range_succ, Finset.smul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hm := mem_range.mp hi
    rw [show n + 1 - 1 - i = n - 1 - i + 1 by omega, pow_succ', mul_smul]
  · simp

theorem telescope (n : ℕ) (w : V) :
    difference U s (tower U s n w) = (U ^ n) w - (s ^ n) • w := by
  induction n with
  | zero => simp [tower]
  | succ n ih =>
    change U (tower U s n w) - s • tower U s n w = _ at ih
    change U (tower U s (n + 1) w) - s • tower U s (n + 1) w = _
    rw [tower_succ, map_add, map_smul, smul_add, pow_succ' U, Module.End.mul_apply,
      pow_succ' s, mul_smul]
    have h := congrArg (fun x => s • x) ih
    dsimp only at h
    rw [smul_sub, smul_sub] at h
    rw [← sub_eq_zero] at h ⊢
    convert h using 1
    abel

/-- Any old operator killing the sum kills every level of the shift. -/
theorem kills_levels {n : ℕ} {w : V} {p : A}
    (indep : ∀ c : ℕ → A, (∑ i ∈ range n, c i • ((U ^ i) w)) = 0 →
      ∀ i < n, c i * p = 0) {a : A} (h : a • tower U s n w = 0) :
    ∀ i < n, a * (s ^ i * p) = 0 := by
  unfold tower at h
  rw [Finset.smul_sum] at h
  simp only [← mul_smul] at h
  intro i hi
  rw [← mul_assoc]
  have hh := indep (fun j => a * s ^ (n - 1 - j)) h (n - 1 - i) (by omega)
  dsimp only at hh
  rw [show n - 1 - (n - 1 - i) = i by omega] at hh
  exact hh

variable [MetricSpace V] (r : A → ℝ)

/-- An independent orbit on p and a rank lower bound for the shift levels. -/
structure Towers : Prop where
  almost : ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (p : A) (w : V),
    p • w = w ∧ r p < δ ∧
    (∀ c : ℕ → A, (∑ i ∈ range n, c i • ((U ^ i) w)) = 0 →
      ∀ i < n, c i * p = 0) ∧
    (∀ a : A, (∀ i < n, a * (s ^ i * p) = s ^ i * p) → 1 / 2 ≤ r a)

structure Size (V : Type*) [AddCommGroup V] [Module A V] [MetricSpace V] (r : A → ℝ) : Prop where
  product : ∀ a b : A, r (a * b) ≤ r b
  tr : ∀ x y : V, dist (x - y) 0 = dist x y
  small : ∀ (a : A) (x : V), dist (a • x) 0 ≤ r a
  exactSize : ∀ x : V, ∃ a : A, a • x = x ∧ r a ≤ dist x 0

theorem small_image (D : Size V r) (T : Towers U s r) :
    Collapse (difference U s) := by
  intro δ hδ
  obtain ⟨n, p, w, hp, hr, hind, hlevels⟩ := T.almost _ (half_pos hδ)
  refine ⟨tower U s n w, ?_, ?_⟩
  · obtain ⟨a, ha, he⟩ := D.exactSize (tower U s n w)
    refine le_trans (hlevels a ?_) he
    intro i hi
    have h := kills_levels U s hind
      (show (1 - a) • tower U s n w = 0 by rw [sub_smul, one_smul, ha, sub_self]) i hi
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  · rw [telescope, D.tr]
    have h₁ : dist ((U ^ n) w) 0 ≤ r p := by
      have hu := D.small p ((U ^ n) w)
      rw [← map_smul, hp] at hu
      exact hu
    have h₂ : dist 0 ((s ^ n) • w) ≤ r (s ^ n * p) := by
      rw [dist_comm]
      have hu := D.small (s ^ n * p) w
      rw [mul_smul, hp] at hu
      exact hu
    have h₃ := dist_triangle ((U ^ n) w) 0 ((s ^ n) • w)
    linarith only [h₁, h₂, h₃, hr, D.product (s ^ n) p]

/-- A bijective continuous difference with a fixed old shift forces continuum density. -/
theorem density_of_towers [CompleteSpace V] (D : Size V r)
    (T : Towers U s r) (hc : Continuous (difference U s)) (hb : Bijective (difference U s))
    {X : Set V} (hd : Dense X) : ∃ i : (ℕ → Bool) → X, Injective i :=
  density D.tr hc hb (small_image U s r D T) hd

#print axioms telescope
#print axioms kills_levels
#print axioms small_image
#print axioms density_of_towers
end Graviterra.ScalarTower
