import TetraStereo.Gaussian.TensorDetectionCoordinates
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Graviterra — range of a positive mixture of orthogonal projections

Use the tensor coordinates as an orthonormal basis. A functional annihilating
the mixture is represented by a vector killed by every summand. Separation
then gives equality of the two ranges without an assumption of commutation.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Module
universe w v z y
variable {V : Type v} [AddCommGroup V] [Module ℝ V] {I : Type w}
  [Fintype I] [DecidableEq I] {J : Type z} [Fintype J] (e : Basis J ℝ V)
  {L : Type y}

def mirror (x : Tensor ℝ V I) : Tensor ℝ V I →ₗ[ℝ] ℝ :=
  synthesize e (fun a => coeff e a x)

theorem represent (f : Tensor ℝ V I →ₗ[ℝ] ℝ) :
    ∃ x, mirror e x = f := by
  refine ⟨∑ a, f (letter e a) • letter e a, ext_letter e ?_⟩
  intro b
  rw [mirror,synthesize_letter]
  exact coeff_sum e (fun a => f (letter e a)) b

theorem square (x : Tensor ℝ V I) : mirror e x x = ∑ a, (coeff e a x)^2 := by
  rw [mirror,synthesize_apply]
  simp only [smul_eq_mul,sq]

theorem definite {x : Tensor ℝ V I} (h : mirror e x x = 0) : x = 0 := by
  rw [square] at h
  apply coeff_ext e
  intro a
  rw [map_zero]
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h a (Finset.mem_univ _))

structure Orthogonal (T : Module.End ℝ (Tensor ℝ V I)) : Prop where
  symm : ∀ a b, entries e T a b = entries e T b a
  idem : ∀ x, T (T x) = T x

variable {e} {T : Module.End ℝ (Tensor ℝ V I)}

theorem Orthogonal.transpose (h : Orthogonal e T) (x y : Tensor ℝ V I) :
    mirror e x (T y) = mirror e (T x) y := by
  suffices eq : (mirror e x).comp T = mirror e (T x) from LinearMap.congr_fun eq y
  apply ext_letter e
  intro b
  rw [LinearMap.comp_apply,mirror,mirror,synthesize_letter,synthesize_apply]
  have htx := congrArg T (expansion e x)
  rw [← htx,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  exact congrArg (fun c => coeff e a x * c) (h.symm a b)

theorem Orthogonal.energy (h : Orthogonal e T) (x : Tensor ℝ V I) :
    mirror e x (T x) = mirror e (T x) (T x) := by
  exact (congrArg (mirror e x) (h.idem x)).symm.trans (h.transpose x (T x))

variable {s : Finset L} {w : L → ℝ} {A : L → Module.End ℝ (Tensor ℝ V I)}

theorem positive_zero (h : ∀ i ∈ s, Orthogonal e (A i)) (pos : ∀ i ∈ s, 0 < w i)
    (x : Tensor ℝ V I) (u : mirror e x ((∑ i ∈ s, w i • A i) x) = 0) :
    ∀ i ∈ s, A i x = 0 := by
  have eq : ∑ i ∈ s, w i * mirror e (A i x) (A i x) = 0 := by
    rw [LinearMap.sum_apply,map_sum] at u
    refine (Finset.sum_congr rfl ?_).trans u
    intro i hi
    rw [LinearMap.smul_apply,map_smul,smul_eq_mul,(h i hi).energy]
  have nn : ∀ i ∈ s, 0 ≤ w i * mirror e (A i x) (A i x) :=
    fun i hi => mul_nonneg (pos i hi).le (by
      rw [square]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro i hi
  exact definite e (eq_zero_of_ne_zero_of_mul_left_eq_zero (pos i hi).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg nn).mp eq i hi))

theorem positive_kernel (h : ∀ i ∈ s, Orthogonal e (A i)) (pos : ∀ i ∈ s, 0 < w i)
    (x : Tensor ℝ V I) : (∑ i ∈ s, w i • A i) x = 0 ↔ ∀ i ∈ s, A i x = 0 := by
  constructor
  · exact fun z => positive_zero h pos x (by rw [z,map_zero])
  intro z
  rw [LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [LinearMap.smul_apply,z i hi,smul_zero]

theorem positive_range (h : ∀ i ∈ s, Orthogonal e (A i)) (pos : ∀ i ∈ s, 0 < w i) :
    LinearMap.range (∑ i ∈ s, w i • A i) = ⨆ i ∈ s, LinearMap.range (A i) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem_biSup fun i _ =>
      Submodule.smul_mem _ _ (LinearMap.mem_range_self _ x)
  refine iSup₂_le fun i hi => ?_
  by_contra bad
  obtain ⟨z,⟨y,rfl⟩,f,hf,eq⟩ := separate bad
  obtain ⟨x,rfl⟩ := represent e f
  have u : mirror e x ((∑ i ∈ s, w i • A i) x) = 0 :=
    hf (LinearMap.mem_range_self _ _)
  have zi := positive_zero h pos x u i hi
  rw [(h i hi).transpose,zi,mirror,synthesize_apply] at eq
  exact zero_ne_one (by simpa only [map_zero,smul_zero,Finset.sum_const_zero] using eq)

end Graviterra.TensorDetection

#print axioms Graviterra.TensorDetection.represent
#print axioms Graviterra.TensorDetection.Orthogonal.energy
#print axioms Graviterra.TensorDetection.positive_kernel
#print axioms Graviterra.TensorDetection.positive_range
