import TetraStereo.Engine.RingRotorSplitBiasNewVShell

/-! # A measurable tournament estimator for finite vector experiments -/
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

def rowsAt (b : ι → E →L[ℝ] ℝ) (x : E) := fun i => b i x

def weight (s : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (c : ℝ) (I : Finset E)
    (u : E) (x : ι → ℝ) :=
  ∑ v ∈ I, exp (c*P.work s b (u-v)) * exp (P.stat s (rowsAt b u) (rowsAt b v) x)

theorem weight_dominates (s : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (c : ℝ) (I : Finset E)
    {u v : E} (hu : u ∈ I) (hv : v ∈ I) (x : ι → ℝ)
    (h : P.weight s b c I v x ≤ P.weight s b c I u x) :
    exp (c*P.work s b (u-v)) ≤ P.weight s b c I u x := by
  have h₁ (a z : E) (hz : z ∈ I)
      (he : 0 ≤ P.stat s (rowsAt b a) (rowsAt b z) x) :
      exp (c*P.work s b (a-z)) ≤ P.weight s b c I a x := by
    refine (le_mul_of_one_le_right (exp_pos _).le (Real.one_le_exp_iff.mpr he)).trans ?_
    exact Finset.single_le_sum (f := fun n => exp (c*P.work s b (a-n)) *
      exp (P.stat s (rowsAt b a) (rowsAt b n) x)) (fun _ _ => by positivity) hz
  rcases le_total 0 (P.stat s (rowsAt b u) (rowsAt b v) x) with he|he
  · exact h₁ u v hv he
  rw [P.work_flip]
  apply le_trans _ h
  apply h₁ v u hu
  rw [P.stat_flip]
  exact neg_nonneg.mpr he

variable [IsProbabilityMeasure P.law]

theorem weight_int (s : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (c : ℝ) (I : Finset E)
    (u t : E) : Integrable (P.weight s b c I u) (P.array s (rowsAt b t)) := by
  unfold weight
  exact integrable_finset_sum _ fun v _ =>
    (P.stat_int s (rowsAt b u) (rowsAt b v) (rowsAt b t)).const_mul _

theorem vector_selector [MeasurableSpace E] [BorelSpace E]
    (s : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (c : ℝ) {I : Finset E} (hI : I.Nonempty) :
    ∃ g : (ι → ℝ) → E, Measurable g ∧
      ∀ x u, u ∈ I → exp (c*P.work s b (u-g x)) ≤ P.weight s b c I u x := by
  classical
  let f := fun u : I => P.weight s b c I u
  have hf (u : I) : Measurable (f u) :=
    Finset.measurable_sum _ fun v _ => measurable_const.mul (P.stat_meas _ _ _).exp
  obtain ⟨u,hu⟩ := hI
  have hn : (Finset.univ : Finset I).Nonempty := ⟨⟨u,hu⟩,Finset.mem_univ _⟩
  obtain ⟨g,hg,h⟩ := select_min f hf Finset.univ hn
  refine ⟨fun x => g x,measurable_subtype_coe.comp hg,?_⟩
  intro x i hi
  exact P.weight_dominates s b c I hi (g x).property x ((h x).2 ⟨i,hi⟩ (Finset.mem_univ _))

assert_kernel_only vector_selector
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
