import TetraStereo.Engine.RingRotorSplitMatrixScore

/-! # Universal decoding of every asymptotic scalar drift in a dependent perturbation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {C : ℝ}


variable {d : ℕ → ℝ}
def Readable (μ : Measure Ω) (X : ℕ → Ω → ℝ) (d : ℕ → ℝ) :=
    ∃ D : (ℕ → ℝ) → ℝ, Measurable D ∧ ∀ᵐ u ∂μ, ∀ (y : ℕ → ℝ) (t : ℝ),
      Tendsto (fun j => (y j - X j u) / d j) atTop (𝓝 t) → D y = t

theorem linear (hm : ∀ n, MemLp (X n) 2 μ) (hi : iIndepFun X μ)
    (hv : ∀ n, variance (X n) μ ≤ C) (hd : ∀ n, d n ≠ 0)
    (hw : ¬ Summable (fun n => d n ^ 2)) : Readable μ X d := by
  let w := fun n => d n ^ 2
  let Y := fun n u => d n * X n u
  have hp : ∀ n, 0 < w n := fun j => sq_pos_of_ne_zero (hd j)
  have hh : Bounds μ Y w C := by
    refine ⟨fun j => (hm j).const_mul _,hi.comp (fun j y => d j * y) (fun _ => by fun_prop),
      fun j => ?_⟩
    rw [show Y j = (fun u => d j * X j u) from rfl,variance_const_mul]
    simpa only [w,mul_comm C] using mul_le_mul_of_nonneg_left (hv j) (sq_nonneg (d j))
  obtain ⟨p,hs,he⟩ := (hh.vanishes hp hw).exists_seq_tendsto_ae
  let D := fun (n : ℕ) (y : ℕ → ℝ) =>
    (∑ j ∈ range (p n), d j * y j) / total w (p n) - ∫ u, score Y w (p n) u ∂μ
  have hmD (n : ℕ) : Measurable (D n) := by unfold D; fun_prop
  refine ⟨fun y => limUnder atTop (fun n => D n y),
    (StronglyMeasurable.limUnder (l := atTop) (f := D) fun n =>
      (hmD n).stronglyMeasurable).measurable,?_⟩
  filter_upwards [he] with u hu y t ht
  have hr : Tendsto (fun j => d j * (y j - X j u) / w j) atTop (𝓝 t) := by
    refine ht.congr fun j => ?_
    have hj := hd j
    unfold w
    field_simp
  have hl := ((prefix_ratio hp hw hr).comp hs.tendsto_atTop).add hu
  rw [add_zero] at hl
  apply Tendsto.limUnder_eq
  apply hl.congr
  intro n
  simp only [D,centered,Function.comp_apply,total,score,Y,mul_sub,sum_sub_distrib,sub_div]
  ring

assert_kernel_only linear
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
