import TetraStereo.Engine.RingRotorSplitBiasNewGrowing

/-! # A finite growing-window failure bound from the terminal walk alone -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open SplitExit Extrema
variable {N M : ℕ} {α L c : ℝ} {w : Word N} {f : ℝ → ℝ} {τ : ℕ → ℝ}

variable {ν : Measure (Word N)} [IsProbabilityMeasure ν] {δ C : ℝ}

theorem height_sum (hn : M ≤ N) (w : Word N) :
    height w M = ∑ i : Fin M, signAt (Fin.castLE hn i) w := by
  have hr : height w M = ∑ i ∈ Finset.range M, jumps w i := by
    clear hn
    induction M with
    | zero => simp [height_zero]
    | succ k ih => rw [height_step,ih,Finset.sum_range_succ]
  rw [hr,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jumps,dif_pos (i.isLt.trans_le hn)]
  rfl

theorem height_tail (hν : ClockLaw ν L δ) (hδ : 1 ≤ δ)
    (hL : 0 < L) (hM : 0 < M) (hn : M ≤ N) (hC : C*L ≤ M/(2*L)) :
    ν.real {w | height w M < C*L} ≤ 4*L^2/M := by
  let Z : Fin M → Word N → ℝ := fun i => signAt (Fin.castLE hn i)
  let X := ∑ i, Z i
  have hm (i : Fin M) : MemLp (Z i) 2 ν := by
    refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun w => by simp [Z,signAt]; split <;> simp
  have hv (i : Fin M) : variance (Z i) ν ≤ 1 := by
    have h' : ∀ᵐ w ∂ν, Z i w ∈ Icc (-1:ℝ) 1 :=
      ae_of_all _ fun w => by unfold Z signAt; split <;> norm_num
    convert variance_le_sq_of_bounded h' (measurable_of_countable _).aemeasurable using 1
    norm_num
  have hb : variance X ν ≤ M := by
    unfold X
    rw [IndepFun.variance_sum (fun i _ => hm i) (fun i _ j _ hij =>
      hν.indep (show Fin.castLE hn i ≠ Fin.castLE hn j from fun h =>
        hij (Fin.ext (congrArg (fun v : Fin N => v.val) h))))]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i))
  have he : (∫ w, X w ∂ν) = M*(δ/L) := by
    simp only [X,Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _ => (hm i).integrable (by norm_num))]
    simp [Z,hν.mean]
  have hp : 0 < (M:ℝ)/(2*L) := by positivity
  have hs : {w | height w M < C*L} ⊆ {w | M/(2*L) ≤ |X w - ∫ z, X z ∂ν|} := by
    intro w hw
    have hw' : X w < C*L := by
      simpa [height_sum hn,X,Z,Finset.sum_apply] using (show height w M < C*L from hw)
    have hmean : 2*((M:ℝ)/(2*L)) ≤ M*(δ/L) := by
      field_simp
      exact hδ
    change ↑M/(2*L) ≤ |X w - ∫ z, X z ∂ν|
    apply le_trans _ (neg_le_abs _)
    rw [he]
    linarith
  have hi : MemLp X 2 ν := by
    rw [show X = fun w => ∑ i, Z i w by ext w; simp [X,Finset.sum_apply]]
    exact memLp_finset_sum _ (fun i _ => hm i)
  have hu := (measure_mono hs).trans ((meas_ge_le_variance_div_sq hi hp).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hb (sq_nonneg _))))
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp
  norm_num

assert_kernel_only height_tail
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
