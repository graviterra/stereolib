import TetraStereo.Engine.RingRotorSplitArcRange
import TetraStereo.Engine.RingRotorStreamRead

/-! # Simultaneous recovery of each observable linear functional -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.Ridge
open GaussianBound
variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable (T : ι → E) (j : ι → κ)

def weight (v : E) (s : Finset ι) (i : ι) := ⟪T i,inv T s v⟫
def estimate (v : E) (s : Finset ι) (w : κ → ℝ) := ∑ i ∈ s, weight T v s i * w (j i)

theorem moments (hj : Function.Injective j) (v : E) (s : Finset ι) :
    MemLp (estimate T j v s) 2 (white κ) ∧
    variance (estimate T j v s) (white κ) ≤ ⟪v,inv T s v⟫ := by
  let ν := fun _ : κ => gaussianReal 0 1
  let X := fun i (w : κ → ℝ) => weight T v s i * w (j i)
  have hX (k : ι) : MemLp (X k) 2 (white κ) := by
    have h₀ : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
    exact (h₀.comp_measurePreserving (measurePreserving_eval_infinitePi ν (j k))).const_mul _
  have h0 : iIndepFun (fun i (x : κ → ℝ) => x i) (white κ) :=
    iIndepFun_infinitePi (P := ν) (X := fun _ (t : ℝ) => t) (fun _ => measurable_id)
  have hi : iIndepFun X (white κ) :=
    (h0.precomp hj).comp (fun i t => weight T v s i * t) (fun _ => by fun_prop)
  refine ⟨memLp_finset_sum s (f := X) (fun i _ => hX i),?_⟩
  have he : estimate T j v s = ∑ i ∈ s, X i := by ext w; simp [estimate,X]
  rw [he, IndepFun.variance_sum (X := X) (s := s) (fun i _ => hX i)
    (fun _ _ _ _ hij => hi.indepFun hij),← solve_form T s v,form,real_inner_self_eq_norm_sq]
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  have hv : variance (fun x : κ → ℝ => x (j i)) (white κ) = 1 := by
    have ht := (measurePreserving_eval_infinitePi ν (j i)).variance_fun_comp
      measurable_id.aemeasurable
    simpa only [ν, white, id_eq, variance_id_gaussianReal, NNReal.coe_one] using ht
  unfold X
  rw [variance_const_mul, hv,mul_one,sq]
  rfl

def centeredRow (v : E) (s : Finset ι) (w : κ → ℝ) :=
  estimate T j v s w - ∫ z, estimate T j v s z ∂white κ

lemma vanishes (hj : Function.Injective j) {v : E} (hv : v ∈ (K T)ᗮ)
    {p : ℕ → Finset ι} (hp : Tendsto p atTop atTop) :
    TendstoInMeasure (white κ) (fun n => centeredRow T j v (p n)) atTop (fun _ => 0) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  have ht := ((tendsto_const_nhds (x := v)).inner (𝕜 := ℝ)
    ((limit T v).comp hp)).div_const (ε^2)
  rw [zero_inv T hv,inner_zero_right,zero_div] at ht
  have he := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => zero_le _) fun n => ?_
  obtain ⟨hX,hv'⟩ := moments T j hj v (p n)
  simp only [Real.dist_eq,sub_zero,centeredRow]
  exact (meas_ge_le_variance_div_sq hX hε).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv' (sq_nonneg _)))

assert_kernel_only moments
assert_kernel_only vanishes
end TetraStereo.Engine.RingSaddle.Ridge
