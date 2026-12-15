import TetraStereo.Combinatorics.UniversalPotentialFinite
import TetraStereo.Combinatorics.UniversalCarbonArithmetic

/-!
# Signed sums and a three-dimensional pair potential

The example combines a spring with a 12–6 term parametrized by its
well position L and depth ε. Both terms share the same equilibrium
separation. The coefficients are exact rationals. This is an analytic
test case with a closed-form bound, without empirical parameter claims.
-/
namespace TetraStereo.Combinatorics.Universal.Potential
open UniversalCarbon

variable {α : Type}

section Arithmetic
variable (ρ : α → ℝ) (a b : Potential α) (q : ℚ) (n : ℕ)

@[simp] theorem val_rat : (rat q).val ρ = q := rfl
@[simp] theorem val_add : (a+b).val ρ = a.val ρ + b.val ρ := rfl
@[simp] theorem val_sub : (a-b).val ρ = a.val ρ - b.val ρ := rfl
@[simp] theorem val_mul : (a*b).val ρ = a.val ρ * b.val ρ := rfl
@[simp] theorem val_div : (a/b).val ρ = a.val ρ / b.val ρ := rfl
@[simp] theorem val_pow : (a^n).val ρ = (a.val ρ)^n := rfl
@[simp] theorem val_sqrt : a.sqrt.val ρ = Real.sqrt (a.val ρ) := rfl

@[simp] theorem defined_rat : (rat q).Defined ρ := trivial
@[simp] theorem defined_add : (a+b).Defined ρ ↔ a.Defined ρ ∧ b.Defined ρ := by
  exact and_congr_right fun _ => ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
@[simp] theorem defined_sub : (a-b).Defined ρ ↔ a.Defined ρ ∧ b.Defined ρ := by
  exact and_congr_right fun _ => ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
@[simp] theorem defined_mul : (a*b).Defined ρ ↔ a.Defined ρ ∧ b.Defined ρ := by
  exact and_congr_right fun _ => ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
@[simp] theorem defined_div : (a/b).Defined ρ ↔
    a.Defined ρ ∧ b.Defined ρ ∧ b.val ρ ≠ 0 := Iff.rfl
@[simp] theorem defined_pow : (a^n).Defined ρ ↔ a.Defined ρ := ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
@[simp] theorem defined_sqrt : a.sqrt.Defined ρ ↔ a.Defined ρ ∧ 0 ≤ a.val ρ := Iff.rfl

end Arithmetic

/-- The signs of the coefficients are unrestricted. Zero coefficients
do not erase the domain conditions of the corresponding term. -/
def weighted : List (ℚ × Potential α) → Potential α
  | [] => rat 0
  | (w,a)::xs => rat w * a + weighted xs

theorem weighted_value (xs : List (ℚ × Potential α)) (ρ : α → ℝ) (z : ℝ) :
    (weighted xs).Value ρ z ↔
    (∀ e ∈ xs, e.2.Defined ρ) ∧ (xs.map fun e => (e.1:ℝ)*e.2.val ρ).sum = z := by
  have h : (weighted xs).Defined ρ ↔ ∀ e ∈ xs, e.2.Defined ρ := by
    induction xs with
    | nil => simp [weighted]
    | cons e xs ih => obtain ⟨w,a⟩ := e; simp [weighted,ih]
  have v : (weighted xs).val ρ = (xs.map fun e => (e.1:ℝ)*e.2.val ρ).sum := by
    clear h
    induction xs with
    | nil => simp [weighted]
    | cons e xs ih => obtain ⟨w,a⟩ := e; simp [weighted,ih]
  rw [Value,h,v]

variable (u v : Vec α) (k ε L : ℚ) (ρ : α → ℝ)

def separation := (poly (sqExpr (minus u v))).sqrt

theorem separation_val :
    (separation u v).val ρ = ‖Vec.realize ρ u - Vec.realize ρ v‖ := by
  rw [separation,val_sqrt,val,eval_sqExpr,realize_minus,Real.sqrt_sq (norm_nonneg _)]

theorem separation_defined : (separation u v).Defined ρ := by
  rw [separation,defined_sqrt,val,eval_sqExpr]
  exact ⟨trivial,sq_nonneg _⟩

def pair : Potential α :=
  let r := separation u v
  let t := rat L / r
  rat (k/2) * (r - rat L)^2 + rat ε * (t^12 - rat 2 * t^6)

noncomputable def pairEnergy (r : ℝ) :=
  (k:ℝ)/2 * (r-L)^2 + (ε:ℝ) * (((L:ℝ)/r)^12 - 2*((L:ℝ)/r)^6)

theorem pair_defined :
    (pair u v k ε L).Defined ρ ↔ Vec.realize ρ u ≠ Vec.realize ρ v := by
  simp [pair,separation_defined,separation_val,sub_eq_zero]

theorem pair_val :
    (pair u v k ε L).val ρ = pairEnergy k ε L ‖Vec.realize ρ u - Vec.realize ρ v‖ := by
  simp [pair,pairEnergy,separation_val]

theorem pair_graph (z : ℝ) :
    let p := pair u v k ε L
    (∃ σ : p.Aux → ℝ, p.finiteGraph.Holds (Sum.elim ρ σ) ∧
      p.finiteOutput.eval (Sum.elim ρ σ) = z) ↔
    Vec.realize ρ u ≠ Vec.realize ρ v ∧
      pairEnergy k ε L ‖Vec.realize ρ u - Vec.realize ρ v‖ = z := by
  dsimp only
  rw [finite_iff,Value,pair_defined,pair_val]

theorem pairEnergy_squares (r : ℝ) :
    pairEnergy k ε L r + ε =
      (k:ℝ)/2 * (r-L)^2 + (ε:ℝ) * (((L:ℝ)/r)^6 - 1)^2 := by
  unfold pairEnergy
  ring

theorem pairEnergy_min (r : ℝ) (hk : 0 < k) (he : 0 ≤ ε) (hl : 0 < L) :
    -(ε:ℝ) ≤ pairEnergy k ε L r ∧
      (pairEnergy k ε L r = -(ε:ℝ) ↔ r = L) := by
  have h₁ : 0 < (k:ℝ)/2 := half_pos (by exact_mod_cast hk)
  have h₂ := mul_nonneg h₁.le (sq_nonneg (r-L))
  have h₃ := mul_nonneg (show 0 ≤ (ε:ℝ) by exact_mod_cast he)
    (sq_nonneg (((L:ℝ)/r)^6 - 1))
  have iden := pairEnergy_squares k ε L r
  refine ⟨by linarith,?_,?_⟩
  · intro h
    by_contra ne
    have h₄ := mul_pos h₁ (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    linarith
  rintro rfl
  have nz : (L:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hl)
  simp [pairEnergy,div_self nz]
  ring

theorem pair_min (hk : 0 < k) (he : 0 ≤ ε) (hl : 0 < L)
    (σ : (pair u v k ε L).Aux → ℝ)
    (h : (pair u v k ε L).finiteGraph.Holds (Sum.elim ρ σ)) :
    let z := (pair u v k ε L).finiteOutput.eval (Sum.elim ρ σ)
    (-(ε:ℝ)) ≤ z ∧ (z = -(ε:ℝ) ↔ ‖Vec.realize ρ u - Vec.realize ρ v‖ = L) := by
  dsimp only
  rw [← ((pair u v k ε L).finite_sound ρ σ h).2,pair_val]
  exact pairEnergy_min _ _ _ _ hk he hl

assert_kernel_only weighted_value
assert_kernel_only pair_graph
assert_kernel_only pairEnergy_squares
assert_kernel_only pairEnergy_min
assert_kernel_only pair_min
end TetraStereo.Combinatorics.Universal.Potential
