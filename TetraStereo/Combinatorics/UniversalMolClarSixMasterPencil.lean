import TetraStereo.Combinatorics.UniversalMolClarSixMasterContact

/-! # Nonvanishing under a tangent constraint, before and after normalization
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q : ℂ[X]} {S : Finset ℂ} {n : ℕ} {z : ℂ}

def Pencil (n : ℕ) (S : Finset ℂ) :=
  ∀ P Q : ℂ[X], P.natDegree ≤ n → Q.natDegree ≤ n → Reflect P → Reflect Q →
    Free P Q → minor P Q 0 1 = 0 → ¬Silent P Q S

theorem adjusted_origin (p : minor P Q 0 1 = 0) (i j : ℕ) (a : ℂ) :
    minor (adjust P Q a j) (adjust Q P a i) 0 1 = 0 := by
  rw [minor,adjust_coeff,adjust_coeff,adjust_coeff,adjust_coeff]
  unfold minor at p ⊢
  linear_combination a^2 * (P.coeff i * Q.coeff j - Q.coeff i * P.coeff j) * p

theorem origin_iff : Pencil n S ↔ Avoid n S 0 := by
  constructor
  · rintro g ⟨⟨u,v⟩,s,a,i,j,p⟩
    refine g _ _ (body_degree u) (body_degree v) (body_real _) (body_real _) p.free ?_ s
    exact (divided_origin u v).symm.trans a
  intro w P Q p q r t h c s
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
  apply w
  refine ⟨(u,v),?_,?_,i,j,?_⟩
  · change Silent (body u) (body v) S
    rw [x,y]
    exact adjust_silent s _ _ _
  · change divided u v 0 = 0
    rw [divided_origin,x,y]
    exact adjusted_origin c _ _ _
  change Pins (body u) (body v) _ _
  rw [x,y]
  exact adjust_pins e

theorem Avoid.separate (h : Avoid n S z) (a : 0 < z.im) :
    RealSection n (insert z S) := by
  intro P Q p q r t f s
  obtain ⟨u,v,e,d⟩ := boxed f p q r t s
  refine h ⟨(u,v),fun _ i => e _ (mem_insert_of_mem i),?_,d⟩
  have u' := e z (mem_insert_self _ _)
  rw [←divided_mul] at u'
  exact (mul_eq_zero.mp u').resolve_left
    (sub_ne_zero.mpr (Complex.conj_eq_iff_im.not.mpr a.ne'))

assert_kernel_only origin_iff
assert_kernel_only Avoid.separate
end
end TetraStereo.Clar.Six.Master
