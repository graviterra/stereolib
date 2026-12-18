import TetraStereo.Combinatorics.UniversalMolClarSixDoubleReverse

/-! # One compact normalization for all coefficient and evaluation minors
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q : ℂ[X]} {n : ℕ}

theorem adjusted_minor {k l : ℕ} (p : minor P Q k l = 0) (i j : ℕ) (a : ℂ) :
    minor (adjust P Q a j) (adjust Q P a i) k l = 0 := by
  rw [minor,adjust_coeff,adjust_coeff,adjust_coeff,adjust_coeff]
  unfold minor at p ⊢
  linear_combination a^2 * (P.coeff i * Q.coeff j - Q.coeff i * P.coeff j) * p

theorem boxed_all (h : Free P Q) (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n)
    (r : Reflect P) (t : Reflect Q) :
    ∃ u v : Boxed n,
      (∃ i j : Fin (n+1), Pins (body u) (body v) i j) ∧
      (∀ i j, minor P Q i j = 0 → minor (body u) (body v) i j = 0) ∧
      (∀ z, secant P Q z (conj z) = 0 → secant (body u) (body v) z (conj z) = 0) := by
  obtain ⟨i,j,e,b⟩ := h.pivot p q
  have g (k l : ℕ) : minor Q P k l = minor P Q l k := by simp [minor,mul_comm]
  have a : conj (minor P Q i j)⁻¹ = (minor P Q i j)⁻¹ := by
    rw [map_inv₀,reflected_minor r t]
  obtain ⟨u,x⟩ := represent (adjust_degree p q) (reflected_adjust r t a)
    (adjusted_bound e b (Nat.le_of_lt_succ j.isLt))
  have d : minor Q P j i ≠ 0 := by rw [g]; exact e
  have l (k) (m : k ≤ n) (l) (y : l ≤ n) : ‖minor Q P k l‖ ≤ ‖minor Q P j i‖ := by
    rw [g,g]
    exact b _ y _ m
  have o := adjusted_bound d l (Nat.le_of_lt_succ i.isLt)
  rw [g] at o
  obtain ⟨v,y⟩ := represent (adjust_degree q p) (reflected_adjust t r a) o
  refine ⟨u,v,?_,?_,?_⟩
  · rw [x,y]
    exact ⟨i,j,adjust_pins e⟩
  · rw [x,y]
    exact fun _ _ m => adjusted_minor m _ _ _
  rw [x,y]
  intro z c
  have s : Silent P Q {z} := by simpa [Silent] using c
  exact adjust_silent s _ _ _ _ (mem_singleton_self _)

assert_kernel_only boxed_all
end
end TetraStereo.Clar.Six.Double
