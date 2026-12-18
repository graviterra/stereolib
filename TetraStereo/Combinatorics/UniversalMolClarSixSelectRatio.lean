import TetraStereo.Combinatorics.UniversalMolClarSixSelectGrid

/-! # Product settings with one unnormalized ratio per site
-/
namespace TetraStereo.Clar.Six.Selection
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*}

def localRow (z : ℂ) (o b : Bool) :=
  if o then if b then 1 else -conj z else if b then z else 1

def cell (z : ℂ) := Physical.projector (localRow z false)
def factor (z : ℂ) := (Real.sqrt (1 + Complex.normSq z) : ℂ)⁻¹
def weight (z : ℂ) := (1 + (Complex.normSq z : ℂ))⁻¹

theorem positive (z : ℂ) : 0 < 1 + Complex.normSq z :=
  add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)

theorem weight_ne (z : ℂ) : weight z ≠ 0 := by
  apply inv_ne_zero
  simpa using Complex.ofReal_ne_zero.mpr (positive z).ne'

theorem square (z : ℂ) : conj (factor z) * factor z = weight z := by
  simp only [factor,weight,map_inv₀,Complex.conj_ofReal,←mul_inv,←Complex.ofReal_mul,
    Real.mul_self_sqrt (positive z).le,Complex.ofReal_add,Complex.ofReal_one]

theorem orthogonal (z : ℂ) (s t : Bool) :
    ∑ b, conj (factor z * localRow z s b) * (factor z * localRow z t b) =
      if s = t then 1 else 0 := by
  have k : (∑ b, conj (localRow z s b) * localRow z t b) =
      if s = t then 1 + (Complex.normSq z : ℂ) else 0 := by
    cases s <;> cases t <;> simp [localRow,Complex.normSq_eq_conj_mul_self] <;> ring
  rw [show (∑ b, conj (factor z * localRow z s b) * (factor z * localRow z t b)) =
    (conj (factor z) * factor z) * ∑ b, conj (localRow z s b) * localRow z t b from by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by rw [map_mul]; ring,k,square]
  split
  · exact inv_mul_cancel₀ (by simpa using Complex.ofReal_ne_zero.mpr (positive z).ne')
  exact mul_zero _

def setting (w : Sites I → ℂ) (z : Bits I) : Row (Sites I) :=
  fun i b => factor (w i) * localRow (w i) (z i) b

theorem basis (w : Sites I → ℂ) : Basis (setting w) :=
  ⟨fun _ _ => rfl,fun i => orthogonal (w i)⟩

theorem real_setting {w : Sites I → ℂ} (h : ∀ i, conj (w i) = w i) (z : Bits I) :
    IsReal (setting w z) := by
  intro i b
  cases b <;> cases e : z i <;> simp [setting,e,factor,localRow,h i]

variable [Fintype I]

def raw (w : Sites I → ℂ) (z : Bits I) : Obs (Bits I) :=
  tens (fun i => Physical.projector (localRow (w i) (z i)))

theorem effect_eq (w : Sites I → ℂ) (z : Bits I) :
    effect (setting w z) = Quantum.scaled (∏ i, weight (w i)) (raw w z) := by
  rw [Physical.effect_tens,raw,←tens_scaled]
  congr 1
  funext i x y
  simp only [Physical.projector,setting,map_mul,Quantum.scaled,←square]
  ring

variable [DecidableEq I]

theorem lab_iff {A B : Obs (Bits I)} {w : Sites I → ℂ} {z : Bits I} :
    pair A (effect (setting w z)) = pair B (effect (setting w z)) ↔
      pair A (raw w z) = pair B (raw w z) := by
  rw [effect_eq,pair_scaled,pair_scaled,mul_right_inj' (prod_ne_zero_iff.mpr fun _ _ => weight_ne _)]

def first (I : Type*) : Bits I := fun _ => false

omit [DecidableEq I] in
theorem first_eq (w : Sites I → ℂ) : raw w (first I) = tens (cell ∘ w) := rfl

assert_kernel_only basis
assert_kernel_only real_setting
assert_kernel_only lab_iff
end
end TetraStereo.Clar.Six.Selection
