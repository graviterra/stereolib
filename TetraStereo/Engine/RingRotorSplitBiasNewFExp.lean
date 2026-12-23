import TetraStereo.Engine.RingRotorSplitBiasNewFPoint

/-! # A marginal test with an exponential error bound under misspecification -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

def shifted (s v x : ℝ) := P.pdf s (x-v)
def vote (s u v x : ℝ) := contest (P.shifted s u x) (P.shifted s v x)

variable [IsProbabilityMeasure P.law]

lemma shifted_density (s v : ℝ) : Density volume (P.marginal s v) (P.shifted s v) :=
  P.density s v

lemma shifted_total (s v : ℝ) : ∫ x, P.shifted s v x = 1 := by
  rw [← integral_add_right_eq_self _ v]
  simp only [shifted,add_sub_cancel_right,P.pdf_total]

lemma vote_meas (s u v : ℝ) : Measurable (P.vote s u v) := by
  have h (w) := (P.shifted_density s w).meas
  unfold vote contest
  fun_prop

lemma shifted_gap (s u v : ℝ) :
    let G := fun x => (√(P.shifted s v x)-√(P.shifted s u x))^2
    Integrable G ∧ (∫ x, G x) = 2 * P.hellinger s (u-v) := by
  intro G
  let g := gap (fun x => √(P.pdf s x)) (u-v)
  have he : G = fun x => g (x-u) := by
    funext x
    simp only [G,shifted,g,gap,show x-u+(u-v) = x-v by ring]
  rw [he,← integral_add_right_eq_self _ u]
  simp only [add_sub_cancel_right]
  exact ⟨(((P.pays s (u-v)).bound (P.pdf_piece s)).1.comp_sub_right u),
    by unfold hellinger g; ring⟩

theorem vote_average (s u v t : ℝ) :
    (∫ x, exp (P.vote s u v x) ∂P.marginal s t) ≤
      exp (P.hellinger s (u-t)-P.hellinger s (u-v)/256) := by
  let p := P.shifted s u
  let q := P.shifted s v
  let r := P.shifted s t
  let F := fun x => exp (P.vote s u v x)
  let D := fun x => (√(q x)-√(p x))^2
  let A := fun x => (√(r x)-√(p x))^2
  have hr := P.shifted_density s t
  have hp := P.shifted_density s u
  have hq := P.shifted_density s v
  have hm : Integrable (fun x => F x*r x) := by
    have hF : Measurable F := (P.vote_meas s u v).exp
    apply (hr.integrable.const_mul (exp 1)).mono' (hF.mul hr.meas).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (hr.nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ((le_abs_self _).trans (contest_abs _ _))) (hr.nonneg _)
  have ha : Integrable A := (P.shifted_gap s u t).1
  have hd : Integrable D := (P.shifted_gap s u v).1
  have h₁ : Integrable (fun x => (q x-p x)/128) := (hq.integrable.sub hp.integrable).div_const _
  have h₂ : Integrable (fun x => r x+(q x-p x)/128) := hr.integrable.add h₁
  have h₃ : Integrable (fun x => r x+(q x-p x)/128 + A x/2) := h₂.add (ha.div_const _)
  have h₄ : Integrable (fun x => r x+(q x-p x)/128 + A x/2-D x/512) :=
    h₃.sub (hd.div_const _)
  rw [hr.law,integral_withDensity_eq_integral_toReal_smul hr.meas.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hr.nonneg _),smul_eq_mul,mul_comm (P.shifted s t _)]
  refine (integral_mono hm h₄ (fun x => contest_point (hp.nonneg x)
    (hq.nonneg x) (hr.nonneg x))).trans ?_
  rw [integral_sub h₃ (hd.div_const _),integral_add h₂ (ha.div_const _),
    integral_add hr.integrable h₁,integral_div,integral_div,integral_div,
    integral_sub hq.integrable hp.integrable]
  unfold D A p q r
  rw [P.shifted_total,P.shifted_total,P.shifted_total,
    (P.shifted_gap s u t).2,(P.shifted_gap s u v).2]
  exact le_trans (by ring_nf; exact le_rfl) (Real.add_one_le_exp _)

assert_kernel_only vote_average
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
