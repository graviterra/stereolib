import TetraStereo.Engine.RingRotorSplitArcRow

/-! # One common event for every launch, even if the launch depends on the bath -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.Ridge
open GaussianBound
variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Countable ι]
variable (T : ι → E) (j : ι → κ)

omit [Countable ι] in
lemma centered_add (v u : E) (s : Finset ι) (w y : κ → ℝ)
    (h : ∀ i, y (j i) = ⟪T i,u⟫ + w (j i)) :
    centeredRow T j v s y = ⟪v,u⟫ - ⟪inv T s v,u⟫ + centeredRow T j v s w := by
  have he := solve_form T s v u
  unfold form at he
  simp only [centeredRow,estimate,h,mul_add,sum_add_distrib,weight]
  linarith

theorem read (hj : Function.Injective j) {v : E} (hv : v ∈ (K T)ᗮ) :
    ∃ D : (κ → ℝ) → ℝ, Measurable D ∧ ∀ᵐ w ∂white κ, ∀ (u : E) (y : κ → ℝ),
      (∀ i, y (j i) = ⟪T i,u⟫ + w (j i)) → D y = ⟪v,u⟫ := by
  classical
  obtain ⟨p,hp⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  obtain ⟨n,hn,ht⟩ := (vanishes T j hj hv hp).exists_seq_tendsto_ae
  refine ⟨fun y => limUnder atTop (fun i => centeredRow T j v (p (n i)) y),?_,?_⟩
  · have hm (s : Finset ι) : Measurable (centeredRow T j v s) := by
      unfold centeredRow estimate
      fun_prop
    exact (StronglyMeasurable.limUnder (l := atTop) (f := fun i => centeredRow T j v (p (n i)))
      (fun i => (hm _).stronglyMeasurable)).measurable
  filter_upwards [ht] with w hw u y hy
  apply Tendsto.limUnder_eq
  have he := ((limit T v).comp (hp.comp hn.tendsto_atTop)).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := u))
  rw [zero_inv T hv,inner_zero_left] at he
  have hh := (he.const_sub ⟪v,u⟫).add hw
  rw [sub_zero,add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun i => (centered_add T j v u _ w y hy).symm)

variable [MeasurableSpace E] [BorelSpace E]

theorem project (hj : Function.Injective j) :
    ∃ D : (κ → ℝ) → (K T)ᗮ, Measurable D ∧ ∀ᵐ w ∂white κ, ∀ (u : E) (y : κ → ℝ),
      (∀ i, y (j i) = ⟪T i,u⟫ + w (j i)) → D y = (K T)ᗮ.orthogonalProjection u := by
  let b := stdOrthonormalBasis ℝ (K T)ᗮ
  choose d hm hd using fun i => read T j hj (b i).property
  refine ⟨fun y => ∑ i, d i y • b i,?_,?_⟩
  · exact Finset.measurable_fun_sum _ fun i _ => (hm i).smul measurable_const
  filter_upwards [ae_all_iff.mpr hd] with w hw u y hy
  rw [b.orthogonalProjection_apply_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hw i u y hy]

assert_kernel_only read
assert_kernel_only project
end TetraStereo.Engine.RingSaddle.Ridge
