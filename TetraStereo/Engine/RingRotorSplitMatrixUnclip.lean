import TetraStereo.Engine.RingRotorSplitMatrixWings

/-! # Removing the cutoff at its own translation scale -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


def tariff := 3 * (P.price + 5 * P.mass)

lemma tariff_pos : 0 < P.tariff := by
  have := P.price_pos
  have := P.mass_pos
  unfold tariff
  positivity

lemma discarded (h x : ℝ) :
    (P.root h x - P.outer h x)^2 ≤ 5 * P.mass * shell P.κ x := by
  refine le_trans ?_ (P.inner_bound h x).2
  rw [inner,← P.sq_root]
  have hp : 0 ≤ P.root h x := sqrt_nonneg _
  have hh : 0 ≤ P.outer h x := mul_nonneg (wing_bounds _).1 hp
  have hu : P.outer h x ≤ P.root h x := mul_le_of_le_one_left hp (wing_bounds _).2
  nlinarith [mul_le_mul_of_nonneg_left hu hh]

lemma trio (a b c : ℝ) : (a+b-c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (b+c)]

theorem root_diff (h : ℝ) {x y : ℝ} (hd : |y-x| ≤ 1) :
    (P.root h y - P.root h x)^2 ≤ P.tariff * (shell P.κ x + shell P.κ y) := by
  have hh : (y-x)^2 ≤ 1 := by nlinarith [sq_abs (y-x),abs_nonneg (y-x)]
  have hp := P.price_pos
  have ho := (P.outer_diff h hd).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp.le hh)
    (add_nonneg (shell_nonneg _ _) (shell_nonneg _ _)))
  have ht := trio (P.outer h y - P.outer h x) (P.root h y - P.outer h y) (P.root h x - P.outer h x)
  unfold tariff
  linarith only [ho,ht,P.discarded h x,P.discarded h y]

def toll := 2 * (∫ x, shell P.κ x)

lemma toll_nonneg : 0 ≤ P.toll := mul_nonneg (by norm_num) (integral_nonneg (shell_nonneg _))

theorem integrate {f : ℝ → ℝ} {u C : ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hu : ∀ x, f x ≤ C * (shell P.κ x + shell P.κ (x+u))) :
    Integrable f ∧ (∫ x, f x) ≤ C * P.toll := by
  have hi := shell_integrable P.small P.large
  have hs := hi.comp_add_right u
  have h := (hi.add hs).const_mul C
  have hb : Integrable f := h.mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hp x)]; exact hu x)
  refine ⟨hb,(integral_mono hb h hu).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hs,integral_add_right_eq_self,toll,two_mul]

assert_kernel_only root_diff
assert_kernel_only integrate
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
