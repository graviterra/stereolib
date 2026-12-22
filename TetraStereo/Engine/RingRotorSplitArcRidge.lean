import TetraStereo.KernelOnly
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! # Arbitrary linear rows, with a unit ridge penalty -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped RealInnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.Ridge
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (T : ι → E) (s : Finset ι)

def normal : E →ₗ[ℝ] E :=
  LinearMap.id + ∑ i ∈ s, (innerₗ E (T i)).smulRight (T i)

def form (u v : E) := ⟪u,v⟫ + ∑ i ∈ s, ⟪T i,u⟫ * ⟪T i,v⟫

lemma pairing (u v : E) : ⟪normal T s u,v⟫ = form T s u v := by
  simp [normal,LinearMap.sum_apply,form,inner_add_left,sum_inner,real_inner_smul_left]

lemma symmetry (u v : E) : form T s u v = form T s v u := by
  unfold form
  rw [real_inner_comm u v]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

lemma positive (u : E) : ‖u‖^2 ≤ form T s u u := by
  rw [form,real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

variable [FiniteDimensional ℝ E]
lemma invertible : Function.Bijective (normal T s) := by
  suffices h : Function.Injective (normal T s) from ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  intro u v h
  have h0 : normal T s (u-v) = 0 := by rw [map_sub,h,sub_self]
  have hh := positive T s (u-v)
  rw [← pairing,h0,inner_zero_left] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

def inv : E →ₗ[ℝ] E := (LinearEquiv.ofBijective _ (invertible T s)).symm.toLinearMap

lemma solve (u : E) : normal T s (inv T s u) = u :=
  (LinearEquiv.ofBijective _ (invertible T s)).apply_symm_apply u

lemma solve_form (u v : E) : form T s (inv T s u) v = ⟪u,v⟫ := by
  rw [← pairing,solve]

omit [FiniteDimensional ℝ E] in
lemma compare (T : ι → E) {s t : Finset ι} (h : s ⊆ t) (u : E) :
    form T s u u ≤ form T t u u :=
  add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => mul_self_nonneg _)) _

lemma completion (u v : E) :
    form T s (v-inv T s u) (v-inv T s u) =
    form T s v v - 2*⟪u,v⟫ + ⟪u,inv T s u⟫ := by
  rw [← pairing,map_sub,solve,inner_sub_left,inner_sub_right,inner_sub_right,
    pairing,pairing,symmetry T s v (inv T s u),solve_form]
  ring

assert_kernel_only solve
assert_kernel_only completion
end TetraStereo.Engine.RingSaddle.Ridge
