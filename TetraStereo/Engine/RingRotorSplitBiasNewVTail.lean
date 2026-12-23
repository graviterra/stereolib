import TetraStereo.Engine.RingRotorSplitBiasNewVBound

/-! # Exponential energy accuracy on bounded balls, including singular row systems -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped Pointwise

variable {s : ι → ℝ} {b : ι → E →L[ℝ] ℝ}

variable [FiniteDimensional ℝ E] [IsProbabilityMeasure P.law]

theorem weight_tail (hs : ∀ i, 0 ≤ s i) {c C m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {I : Finset E} (hI : P.packed s b m I) {u t : E} (hu : ‖u‖ ≤ m)
    {g : (ι → ℝ) → E}
    (hg : ∀ x, exp (c*P.work s b (u-g x)) ≤ P.weight s b c I u x)
    (hn : P.work s b (u-t) ≤ 1)
    (h₁ : P.deficitSum s (rowsAt b u) (rowsAt b t) ≤ C)
    (h₂ : ∀ v ∈ I, 512*c*P.work s b (u-v) ≤ P.deficitSum s (rowsAt b u) (rowsAt b v))
    (R : ℝ) :
    (P.array s (rowsAt b t)).real {x | 4*(R+1) < P.work s b (g x-t)} ≤
      exp C * P.seriesBound (Module.finrank ℝ E) c * exp (-c*R) := by
  have hsub : {x | 4*(R+1) < P.work s b (g x-t)} ⊆
      {x | exp (c*R) ≤ P.weight s b c I u x} := by
    intro x hx
    apply le_trans _ (hg x)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hc.le
    change 4*(R+1) < P.work s b (g x-t) at hx
    linarith only [P.work_triangle hs b (g x) t u,hx,hn]
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
    (exp_pos _).le)
  exact (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => (exp_pos _).le.trans (hg x))
    (P.weight_int s b c I u t) _).trans (P.weight_mean hs hc hm hI hu h₁ h₂)

variable [MeasurableSpace E] [BorelSpace E]

theorem vector_accuracy (hj : P.κ = 1 → P.left ≠ P.right) {m : ℝ} (hm : 0 < m) (B : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {ι : Type} [Fintype ι]
      {s : ι → ℝ} {b : ι → E →L[ℝ] ℝ}, (∀ n, s n ∈ Icc (0:ℝ) 1) →
      (∀ n, ‖b n‖ ≤ B) →
      ∃ g : (ι → ℝ) → E, Measurable g ∧ ∀ t : E, ‖t‖ ≤ m → ∀ R : ℝ,
        (P.array s (rowsAt b t)).real {x | 4*(R+1) < P.work s b (g x-t)} ≤ K*exp (-c*R) := by
  obtain ⟨a,C,ha,hC,h⟩ := P.hellinger_bounded hj (B*(2*m))
  let c := a/512
  have hc : 0 < c := by unfold c; positivity
  let K := exp C * P.seriesBound (Module.finrank ℝ E) c
  refine ⟨c,max K 1,hc,one_pos.trans_le (le_max_right _ _),?_⟩
  intro ι _ s b hs hb
  have h₀ (n) := (hs n).1
  obtain ⟨I,hI,hnet⟩ := P.finite_net h₀ b hm
  obtain ⟨z,hz,_⟩ := hnet 0 (by simpa using hm.le)
  obtain ⟨g,hg,hg'⟩ := P.vector_selector s b c ⟨z,hz⟩
  refine ⟨g,hg,?_⟩
  intro t ht R
  obtain ⟨u,hu,hn⟩ := hnet t ht
  have hh {v : E} (hv : ‖v‖ ≤ m) := P.work_sandwich hs hb h (hI.1 u hu) hv
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left K 1) (exp_pos _).le)
  apply P.weight_tail h₀ hc hm hI (hI.1 u hu) (fun x => hg' x u hu) hn
  · exact (hh ht).2.trans (mul_le_of_le_one_right hC.le hn)
  intro v hv
  rw [show 512*c = a by unfold c; ring]
  exact (hh (hI.1 v hv)).1

assert_kernel_only vector_accuracy
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
