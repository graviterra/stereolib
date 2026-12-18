import TetraStereo.Combinatorics.UniversalMolClarSixBonds

/-! # Finite mixtures of matching ensembles with nonnegative weights -/
namespace TetraStereo.Clar.Six
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {H K : Type*} {r : ℕ}

section
variable [Fintype H]

def pairing (O : Obs H) : Obs H →ₗ[ℝ] ℂ where
  toFun X := Quantum.pair X O
  map_add' X Y := by simp [Quantum.pair,add_mul,sum_add_distrib]
  map_smul' t X := by simp [Quantum.pair,←Complex.coe_smul,←mul_sum,mul_assoc]

def probe (O : Obs H) : Obs H →ₗ[ℝ] ℝ where
  toFun X := (pairing O X).re
  map_add' X Y := by simp
  map_smul' t X := by simp

theorem apply_pairing (O : Obs H) (A : Ens H r) : pairing O (gram A) = read A O := rfl

theorem apply_probe {J : Type*} [Fintype J] [DecidableEq J] (w : Quantum.Word J)
    (A : Ens (Spin J) r) : (probe (matrix w) (gram A) : ℂ) = read A (matrix w) :=
  moments A w

end

variable [Fintype K] {A : K → Ens H r} {a : K → ℝ}

def pool (A : K → Ens H r) (a : K → ℝ) : Ens H (Fintype.card (K × Fin r)) :=
  fun x j => let k := (Fintype.equivFin (K × Fin r)).symm j
             (Real.sqrt (a k.1) : ℂ) * A k.1 x k.2

theorem pool_gram (A : K → Ens H r) (pos : ∀ i, 0 ≤ a i) :
    gram (pool A a) = ∑ i, a i • gram (A i) := by
  funext x y
  rw [gram,←Equiv.sum_comp (Fintype.equivFin (K × Fin r)),Fintype.sum_prod_type]
  simp only [sum_apply,Pi.smul_apply,←Complex.coe_smul,smul_eq_mul,gram,mul_sum,pool,
    Equiv.symm_apply_apply,map_mul,Complex.conj_ofReal]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm,←Complex.ofReal_mul,Real.mul_self_sqrt (pos i)]

theorem pool_real (a : K → ℝ) (h : ∀ i, RealColumns (A i)) : RealColumns (pool A a) := by
  unfold RealColumns at h
  intro x j
  simp only [pool,map_mul,Complex.conj_ofReal,h]

theorem pool_drawn {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
    {B : K → Ens (Bits I) r} (a : K → ℝ)
    (h : ∀ i, Support.Drawn E (B i)) : Support.Drawn E (pool B a) := by
  apply Support.drawn_iff.mpr
  intro j
  let k := (Fintype.equivFin (K × Fin r)).symm j
  exact Submodule.smul_mem _ (Real.sqrt (a k.1) : ℂ) (Support.drawn_iff.mp (h k.1) k.2)

theorem pool_read [Fintype H] (A : K → Ens H r) (pos : ∀ i, 0 ≤ a i) (O : Obs H) :
    read (pool A a) O = ∑ i, (a i : ℂ) * read (A i) O := by
  rw [←apply_pairing,pool_gram _ pos,map_sum]
  simp only [map_smul,apply_pairing]
  simp only [←Complex.coe_smul,smul_eq_mul]

theorem pool_energy [Fintype H] (pos : ∀ i, 0 ≤ a i) (unit : ∑ i, a i = 1)
    (h : ∀ i, read (A i) eye = 1) : energy (pool A a) = 1 := by
  apply Complex.ofReal_injective
  rw [←read_energy,pool_read _ pos]
  simp only [h,mul_one,←Complex.ofReal_sum,unit]

assert_kernel_only pool_gram
assert_kernel_only pool_drawn
assert_kernel_only pool_energy
end
end TetraStereo.Clar.Six
