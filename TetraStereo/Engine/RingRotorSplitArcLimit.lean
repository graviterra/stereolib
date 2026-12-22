import TetraStereo.Engine.RingRotorSplitArcRidge

/-! # Resolvent limit along arbitrary finite subsets of the observed rows -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped RealInnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.Ridge
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (T : ι → E)

lemma difference {s t : Finset ι} (h : s ⊆ t) (u : E) :
    ‖inv T t u - inv T s u‖^2 ≤ ⟪u,inv T s u⟫ - ⟪u,inv T t u⟫ := by
  have hs := positive T s (inv T t u - inv T s u)
  have ht := compare T h (inv T t u)
  rw [solve_form] at ht
  rw [completion] at hs
  linarith

lemma diag (u : E) (s : Finset ι) : 0 ≤ ⟪u,inv T s u⟫ := by
  rw [← solve_form T s]
  exact (sq_nonneg _).trans (positive _ _ _)

lemma converges (u : E) : ∃ y : E, Tendsto (fun s => inv T s u) atTop (𝓝 y) := by
  classical
  let f := fun s => ⟪u,inv T s u⟫
  have ha : Antitone f := fun s t h => sub_nonneg.mp
    ((sq_nonneg _).trans (difference T h u))
  have hl := tendsto_atTop_ciInf ha (show BddBelow (Set.range f) from
    ⟨0,by rintro _ ⟨s,rfl⟩; exact diag _ _ _⟩)
  haveI := FiniteDimensional.complete ℝ E
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨s,hs⟩ := (hl.eventually (gt_mem_nhds
    (show (⨅ t, f t) < (⨅ t, f t) + ε^2 by linarith [sq_pos_of_pos hε]))).exists
  refine ⟨s,fun t ht => ?_⟩
  rw [dist_eq_norm]
  have hi := ciInf_le (show BddBelow (Set.range f) from
    ⟨0,by rintro _ ⟨j,rfl⟩; exact diag _ _ _⟩) t
  have hd : ‖inv T t u - inv T s u‖^2 ≤ f s - f t := difference T ht u
  nlinarith

def C : E →ₗ[ℝ] E where
  toFun u := (converges T u).choose
  map_add' u v := tendsto_nhds_unique (converges T (u+v)).choose_spec
    (by simpa only [map_add] using
      (converges T u).choose_spec.add (converges T v).choose_spec)
  map_smul' a u := tendsto_nhds_unique (converges T (a • u)).choose_spec
    (by simpa only [map_smul, RingHom.id_apply] using
      (converges T u).choose_spec.const_smul a)

lemma limit (u : E) : Tendsto (fun s => inv T s u) atTop (𝓝 (C T u)) :=
  (converges T u).choose_spec

lemma self_adj (u v : E) : ⟪C T u,v⟫ = ⟪u,C T v⟫ := by
  have hu := (limit T u).inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))
  have hv := (tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) (limit T v)
  refine tendsto_nhds_unique hu (hv.congr' (Eventually.of_forall fun s => ?_))
  rw [← solve_form T s u, symmetry, solve_form, real_inner_comm]

assert_kernel_only limit
assert_kernel_only self_adj
end TetraStereo.Engine.RingSaddle.Ridge
