import TetraStereo.Combinatorics.UniversalMolClarFourAtoms

/-! # A full-dimensional set of physical mixtures -/
namespace TetraStereo.Clar.Four
open Finset Quantum Support Matching Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {H : Type*} [Fintype H] {r : ℕ}

def mix (a : H × H → ℝ) : Ens H (Fintype.card (H × H)) :=
  fun x j => let d := (Fintype.equivFin (H × H)).symm j
             (Real.sqrt (a d) : ℂ) * atom d x

theorem gram_mix (a : H × H → ℝ) (p : ∀ j, 0 ≤ a j) : gram (mix a) = synth a := by
  funext x y
  change (∑ j, conj (mix a x j) * mix a y j) = ∑ d,
    (a d : ℂ) * (conj (atom d x) * atom d y)
  rw [← Equiv.sum_comp (Fintype.equivFin (H × H))]
  apply sum_congr rfl
  intro d _
  simp only [mix,Equiv.symm_apply_apply,map_mul,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,←Complex.ofReal_mul,Real.mul_self_sqrt (p d)]

def mass : Obs H →ₗ[ℝ] ℝ where
  toFun M := ∑ x, (M x x).re
  map_add' M N := by simp [sum_add_distrib]
  map_smul' c M := by simp [mul_sum]

theorem mass_gram (A : Ens H r) : mass (gram A) = energy A := by
  have e (a : ℂ) : (conj a * a).re = Complex.normSq a := by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  simp [mass,gram,energy,Complex.re_sum,e]

variable {I : Type*} [Fintype I] {E : I → I → Prop}

def Data (E : I → I → Prop) (M : Obs (Bits I)) :=
  ∃ (r : ℕ) (A : Ens (Bits I) r), Drawn E A ∧ energy A = 1 ∧ gram A = M

def cone (E : I → I → Prop) := (extend E).comp synth

theorem cone_inj (c : Chart E) : Function.Injective (cone E) :=
  (extend_inj c).comp synth_inj

theorem cone_gram (a : Pair E → ℝ) (p : ∀ j, 0 ≤ a j) :
    gram (encode (Product.code E) (mix a)) = cone E a := by
  rw [state_encode,gram_mix a p]
  rfl

theorem data (a : Pair E → ℝ) (p : ∀ j, 0 ≤ a j) (h : mass (cone E a) = 1) :
    Data E (cone E a) := by
  refine ⟨_,_,Product.encode_iff.mpr ⟨mix a,rfl⟩,?_,cone_gram a p⟩
  rw [←mass_gram,cone_gram _ p,h]

assert_kernel_only gram_mix
assert_kernel_only cone_inj
assert_kernel_only data
end
end TetraStereo.Clar.Four
