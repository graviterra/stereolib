import TetraStereo.Gaussian.HatArithmeticSquares
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Graviterra — a pure field formula for integral residue classes

A presentation supplies a common denominator with a precision guarantee.
The square equation then recognizes exactly the image of integer sequences,
even when its witness initially has a denominator.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Function

def den (j : ℕ → ℕ) : ℕ → ℤ := fun i => 2 ^ j i

structure Precision (K : Type) [Field K] (u : Ultrafilter ℕ) (N : ℕ → ℕ) where
  ρ : (ℕ → ℤ) →+* K
  kill : ∀ a, (∀ᶠ i in u, (2:ℤ)^N i ∣ a i) → ρ a = 0
  standard : ∀ a, ρ a = 0 → ∀ m : ℕ, ∀ᶠ i in u, (2:ℤ)^m ∣ a i
  common : ∀ x y : K, ∃ (j : ℕ → ℕ) (a b : ℕ → ℤ), ρ (den j) ≠ 0 ∧
    ρ (den j) * x = ρ a ∧ ρ (den j) * y = ρ b ∧
    ∀ c, ρ c = 0 → ∀ᶠ i in u, (2:ℤ)^(2*j i+3) ∣ c i

namespace Precision

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {N : ℕ → ℕ} (P : Precision K u N)

theorem congr {a b : ℕ → ℤ} (h : a =ᶠ[u] b) : P.ρ a = P.ρ b := by
  rw [← sub_eq_zero,← map_sub]
  apply P.kill
  filter_upwards [h] with i hi
  rw [Pi.sub_apply,hi,sub_self]
  exact dvd_zero _

theorem factor (a : ℕ → ℤ) (j : ℕ → ℕ)
    (h : ∀ᶠ i in u, (2:ℤ)^j i ∣ a i) :
    ∃ b : ℕ → ℤ, P.ρ a = P.ρ (den j) * P.ρ b := by
  refine ⟨fun i => a i / 2^j i,?_⟩
  rw [← map_mul]
  apply P.congr
  filter_upwards [h] with i hi
  exact (Int.mul_ediv_cancel' hi).symm

theorem integral_iff (x : K) :
    x ∈ P.ρ.range ↔ ∃ y : K, y^2 = 1+8*x^2 := by
  constructor
  · rintro ⟨a,rfl⟩
    choose b hb using fun i => finite_root (a i) (N i)
    have h : P.ρ (b^2-(1+8*a^2)) = 0 := by
      apply P.kill
      refine Eventually.of_forall fun i => ?_
      simpa only [Pi.sub_apply,Pi.pow_apply,Pi.add_apply,Pi.one_apply,Pi.mul_apply,
        Pi.ofNat_apply] using hb i
    rw [map_sub,map_pow,map_add,map_one,map_mul,map_ofNat,map_pow,sub_eq_zero] at h
    exact ⟨P.ρ b,h⟩
  rintro ⟨y,hy⟩
  obtain ⟨j,a,b,hs,ha,hb,hc⟩ := P.common x y
  have he : P.ρ (b^2-((den j)^2+8*a^2)) = 0 := by
    rw [map_sub,map_pow,map_add,map_pow,map_mul,map_ofNat,map_pow,← ha,← hb,mul_pow,hy]
    ring
  have hd : ∀ᶠ i in u, (2:ℤ)^j i ∣ a i := by
    filter_upwards [hc _ he] with i hi
    apply square_divides _ _ (b i)
    simpa only [Pi.sub_apply,Pi.pow_apply,Pi.add_apply,Pi.mul_apply,Pi.ofNat_apply,den] using hi
  obtain ⟨c,hc'⟩ := P.factor a j hd
  exact ⟨c,mul_left_cancel₀ hs (hc'.symm.trans ha.symm)⟩

#print axioms congr
#print axioms factor
#print axioms integral_iff

end Precision
end Graviterra.Hat.Arithmetic
