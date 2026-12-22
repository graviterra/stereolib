import TetraStereo.Gaussian.TensorDetectionSeparate
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Data.Matrix.Basic

/-!
# Graviterra — coordinates for an actual algebraic tensor space

In a finite basis the tensor words and coordinate products are dual.
This makes the correspondence between tensor operators and their
matrices reversible, including the cases of no basis vectors or no slots.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Function Module
universe u v w z y
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {I : Type w} [Fintype I] {J : Type z} (e : Basis J K V)
  {W : Type y} [AddCommGroup W] [Module K W]

def letter (a : I → J) : Tensor K V I := word K (e ∘ a)

def coeff (a : I → J) : Tensor K V I →ₗ[K] K := product (fun i => e.coord (a i))

theorem coeff_same (a : I → J) : coeff e a (letter e a) = 1 := by
  classical
  rw [coeff,letter,product_word]
  simp [Basis.coord_apply]

theorem coeff_diff {a b : I → J} (h : a ≠ b) : coeff e a (letter e b) = 0 := by
  classical
  rw [coeff,letter,product_word]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Basis.coord_apply,hi])

theorem ext_letter {S T : Tensor K V I →ₗ[K] W}
    (h : ∀ a, S (letter e a) = T (letter e a)) : S = T := by
  have eq : S.compMultilinearMap (word K) = T.compMultilinearMap (word K) :=
    Basis.ext_multilinear (ιM := fun _ => J) (fun _ => e) h
  exact ext (MultilinearMap.congr_fun eq)

variable [DecidableEq I] [Fintype J]

def synthesize (f : (I → J) → W) : Tensor K V I →ₗ[K] W :=
  ∑ a, (coeff e a).smulRight (f a)

theorem synthesize_apply (f : (I → J) → W) (t : Tensor K V I) :
    synthesize e f t = ∑ a, coeff e a t • f a := by
  rw [synthesize, LinearMap.sum_apply]
  rfl

theorem synthesize_letter (f : (I → J) → W) (a : I → J) :
    synthesize e f (letter e a) = f a := by
  rw [synthesize_apply,Finset.sum_eq_single a]
  · rw [coeff_same,one_smul]
  · intro b _ hb
    rw [coeff_diff e hb,zero_smul]
  exact fun ha => (ha (Finset.mem_univ a)).elim

theorem expansion (t : Tensor K V I) : ∑ a, coeff e a t • letter e a = t := by
  have eq : synthesize e (letter e) = (LinearMap.id : Tensor K V I →ₗ[K] Tensor K V I) :=
    ext_letter e (synthesize_letter e (letter e))
  exact (synthesize_apply e (letter e) t).symm.trans (LinearMap.congr_fun eq t)

theorem coeff_ext {x y : Tensor K V I} (h : ∀ a, coeff e a x = coeff e a y) : x = y :=
  (expansion e x).symm.trans ((Finset.sum_congr rfl fun a _ => by rw [h a]).trans (expansion e y))

theorem coeff_sum (f : (I → J) → K) (b : I → J) :
    coeff e b (∑ a, f a • letter e a) = f b := by
  rw [map_sum, Finset.sum_eq_single b]
  · rw [map_smul,coeff_same,smul_eq_mul,mul_one]
  · intro a _ ha
    rw [map_smul,coeff_diff e (Ne.symm ha),smul_zero]
  exact fun ha => (ha (Finset.mem_univ b)).elim

omit [DecidableEq I] [Fintype J] in
def entries (T : Module.End K (Tensor K V I)) : Matrix (I → J) (I → J) K :=
  Matrix.of fun a b => coeff e a (T (letter e b))

def operator (M : Matrix (I → J) (I → J) K) : Module.End K (Tensor K V I) :=
  synthesize e fun b => ∑ a, M a b • letter e a

theorem entries_operator (M : Matrix (I → J) (I → J) K) :
    entries e (operator e M) = M := by
  apply Matrix.ext
  intro a b
  change coeff e a (operator e M (letter e b)) = M a b
  rw [operator,synthesize_letter]
  exact coeff_sum e (fun a => M a b) a

theorem operator_entries (T : Module.End K (Tensor K V I)) :
    operator e (entries e T) = T := by
  apply ext_letter e
  intro a
  rw [operator,synthesize_letter]
  exact expansion e (T (letter e a))

end Graviterra.TensorDetection

#print axioms Graviterra.TensorDetection.expansion
#print axioms Graviterra.TensorDetection.coeff_ext
#print axioms Graviterra.TensorDetection.entries_operator
#print axioms Graviterra.TensorDetection.operator_entries
