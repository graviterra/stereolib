import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuNull

/-! # Orthogonal conjugate states and their alternating response
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {H : Type*}

def wave (x y : RVec H) (s : H) : ℂ := ⟨x s,y s⟩

theorem conj_wave (x y : RVec H) (s : H) : conj (wave x y s) = wave x (-y) s := rfl

def skew (x : RVec H) : RVec H →ₗ[ℝ] Obs H where
  toFun y := fun s t => 2 * Complex.I * ((x s : ℂ) * y t - y s * x t)
  map_add' y z := by
    funext s t
    simp only [Pi.add_apply,Complex.ofReal_add]
    ring
  map_smul' r y := by
    funext s t
    simp only [Pi.smul_apply,←Complex.coe_smul,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply]
    ring

theorem wave_eq (x y : RVec H) (s : H) : wave x y s = (x s : ℂ) + Complex.I * y s := by
  apply Complex.ext <;> simp [wave]

theorem skew_gram (x y : RVec H) :
    gram (vector (wave x y)) - gram (vector (wave x (-y))) = skew x y := by
  funext s t
  simp only [Pi.sub_apply,gram,vector,Fintype.sum_unique,wave_eq,map_add,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Pi.neg_apply,Complex.ofReal_neg,map_neg]
  change _ = 2 * Complex.I * ((x s : ℂ) * y t - y s * x t)
  ring

variable [Fintype H] {x y : RVec H}

theorem wave_energy (x y : RVec H) :
    energy (vector (wave x y)) = against x x + against y y := by
  simp [energy,wave,vector,Complex.normSq_apply,against,sum_add_distrib]

theorem wave_inner (x y : RVec H) :
    form (wave x y) (wave x (-y)) eye =
      (against x x : ℂ) - (against y y : ℂ) - 2 * Complex.I * against x y := by
  rw [form_eye]
  simp only [against,LinearMap.coe_mk,AddHom.coe_mk,Complex.ofReal_sum,Complex.ofReal_mul,
    ←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro s _
  simp only [wave_eq,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Pi.neg_apply,
    Complex.ofReal_neg]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem orthogonal (s : against x x = 1/2) (t : against y y = 1/2)
    (o : against x y = 0) :
    energy (vector (wave x y)) = 1 ∧ energy (vector (wave x (-y))) = 1 ∧
      form (wave x y) (wave x (-y)) eye = 0 := by
  have n : against (-y) (-y) = against y y := by simp [against]
  norm_num [wave_energy,wave_inner,s,t,n,o]

assert_kernel_only skew_gram
assert_kernel_only orthogonal
end
end TetraStereo.Clar.Six.Menu
