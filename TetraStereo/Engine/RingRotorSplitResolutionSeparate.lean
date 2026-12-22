import TetraStereo.Engine.RingRotorSplitResolutionSimulate

/-! # Finite testing bound for the forward comparison -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Resolution

open Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} [IsProbabilityMeasure μ]
  {V : ℝ → Measure ℝ} [∀ δ, IsProbabilityMeasure (V δ)]
  {f : ℝ → ℝ} {b : ℝ}

theorem Accurate.separate (h : Accurate V f b) (P : Process μ ℱ B)
    (n : ℕ) (hn : 0 < n) :
    1 - b/(1/(2*(n:ℝ)))^2 - 2/n ≤ deficiency P.curveLaw V := by
  have hn' : 0 < (n:ℝ) := by positivity
  let a : ℝ := 1/(2*(n:ℝ))
  have ha : 0 < a := by unfold a; positivity
  let d (i : Fin n) := 1+(i.val:ℝ)/n
  have hd (i : Fin n) : d i ∈ Icc (1:ℝ) 2 := by
    have hi : (i.val:ℝ)/n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast i.isLt.le)
    exact ⟨le_add_of_nonneg_right (by positivity),by unfold d; linarith⟩
  let E (i : Fin n) := {u | (f u - d i)^2 < a^2}
  have he (i : Fin n) : MeasurableSet (E i) :=
    measurableSet_lt ((h.meas.sub measurable_const).pow_const 2) measurable_const
  have sep (i j : Fin n) (hij : i < j) : d i + 2*a ≤ d j := by
    have h' : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    unfold d a
    field_simp
    linarith
  have hp : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro u hi hj
    change (f u - d i)^2 < a^2 at hi
    change (f u - d j)^2 < a^2 at hj
    have h₁ := abs_lt.mp (lt_of_pow_lt_pow_left₀ 2 ha.le ((sq_abs _).trans_lt hi))
    have h₂ := abs_lt.mp (lt_of_pow_lt_pow_left₀ 2 ha.le ((sq_abs _).trans_lt hj))
    rcases lt_or_gt_of_ne hij with h'|h'
    · linarith [sep i j h']
    · linarith [sep j i h']
  apply pack_lower P hn d hd E he hp
  intro i
  have hm := h.mse _ (hd i)
  have hc : (V (d i)).real (E i)ᶜ ≤ b / a^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    rw [mul_comm,show (E i)ᶜ = {u | a^2 ≤ (f u - d i)^2} by ext; simp [E]]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun u => sq_nonneg _) hm.1 _).trans hm.2
  rw [probReal_compl_eq_one_sub (he i)] at hc
  change 1 - b / a^2 ≤ _
  linarith

assert_kernel_only Accurate.separate
end TetraStereo.Engine.RingSaddle.Resolution
