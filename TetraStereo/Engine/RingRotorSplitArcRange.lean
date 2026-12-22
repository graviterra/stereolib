import TetraStereo.Engine.RingRotorSplitArcLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The limiting resolvent has precisely the space of finite-energy shifts as range -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped RealInnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.Ridge
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (T : ι → E)

abbrev K := LinearMap.range (C T)

lemma finite (u : E) : Summable (fun i => ⟪T i,C T u⟫^2) := by
  classical
  refine summable_of_sum_le (c := ⟪u,C T u⟫) (fun _ => sq_nonneg _) fun t => ?_
  have hl : Tendsto (fun s => ∑ i ∈ t, ⟪T i,inv T s u⟫^2) atTop
      (𝓝 (∑ i ∈ t, ⟪T i,C T u⟫^2)) :=
    tendsto_finset_sum _ fun _ _ => (tendsto_const_nhds.inner (limit T u)).pow _
  refine le_of_tendsto_of_tendsto hl (tendsto_const_nhds.inner (limit T u)) ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  have hh := compare T hs (inv T s u)
  rw [solve_form,form,real_inner_self_eq_norm_sq] at hh
  simp only [sq] at hh ⊢
  exact le_trans (le_add_of_nonneg_left (mul_self_nonneg _)) hh

lemma zero_inv {v : E} (h : v ∈ (K T)ᗮ) : C T v = 0 := by
  have he : ⟪C T v,C T v⟫ = 0 := by
    rw [self_adj]
    exact ((K T).mem_orthogonal' _).mp h _ ⟨_,rfl⟩
  exact inner_self_eq_zero.mp he

lemma dual_bound {u v : E} (h : Summable (fun i => ⟪T i,u⟫^2)) (hv : v ∈ (K T)ᗮ) :
    2*⟪v,u⟫ ≤ ‖u‖^2 + ∑' i, ⟪T i,u⟫^2 := by
  classical
  have ht := (tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) (limit T v)
  rw [zero_inv T hv,inner_zero_right] at ht
  have he := (((show Tendsto (fun s : Finset ι => ∑ i ∈ s, ⟪T i,u⟫^2) atTop (𝓝 (∑' i, ⟪T i,u⟫^2)) from h.hasSum).const_add (‖u‖^2)).add ht)
  rw [add_zero] at he
  apply ge_of_tendsto he
  refine Eventually.of_forall fun s => ?_
  have hh := positive T s (u-inv T s v)
  rw [completion,form,real_inner_self_eq_norm_sq] at hh
  simp only [← sq] at hh
  linarith [sq_nonneg (‖u-inv T s v‖)]

theorem range_iff (u : E) : u ∈ K T ↔ Summable (fun i => ⟪T i,u⟫^2) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact finite T v
  intro hu
  rw [← (K T).orthogonal_orthogonal]
  apply ((K T)ᗮ.mem_orthogonal _).mpr
  intro v hv
  by_contra hn
  let A := ‖u‖^2 + ∑' i, ⟪T i,u⟫^2
  have hh : 2 * ⟪((A+1)/(2*⟪v,u⟫)) • v,u⟫ ≤ A :=
    dual_bound T hu ((K T)ᗮ.smul_mem _ hv)
  rw [real_inner_smul_left, mul_left_comm,← mul_assoc] at hh
  field_simp at hh
  linarith

assert_kernel_only range_iff
end TetraStereo.Engine.RingSaddle.Ridge
