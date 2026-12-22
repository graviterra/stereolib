import TetraStereo.Engine.RingRotorSplitProfileNewJet

/-!
# The two local information models
The positive factor multiplying either model disappears in the log slope.
At center c the rising profile has information 1+exp(2(s-c)), the falling
one has information 1/(1+exp(-2(s-c))).
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse

def model (up : Bool) (c x : ℝ) : ℝ :=
  if up then 1 + exp (-2*c) * x⁻¹ else (1 + exp (2*c)*x)⁻¹

private def extended (up : Bool) (c : ℝ) (z : ℂ) : ℂ :=
  if up then 1 + ↑(exp (-2*c)) * (variance z)⁻¹ else (1 + ↑(exp (2*c))*variance z)⁻¹

private theorem extended_real (up : Bool) (c x : ℝ) :
    extended up c x = ↑(model up c (exp (-2*x))) := by
  cases up <;> simp [extended,model,variance]

private theorem extended_good (up : Bool) (c : ℝ) {s : ℝ} {z : ℂ} (hz : z ∈ disk s) :
    0 ≤ (extended up c z).re ∧ DifferentiableAt ℂ (extended up c) z := by
  have hp : 0 < (variance z).re := disk_half hz
  have hv : DifferentiableAt ℂ variance z := by unfold variance; fun_prop
  have hn : variance z ≠ 0 := Complex.exp_ne_zero _
  cases up
  · have hr : 0 < (1 + ↑(exp (2*c))*variance z).re := by
      simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      positivity
    have hi : 1 + ↑(exp (2*c))*variance z ≠ 0 := by intro he; rw [he,Complex.zero_re] at hr; exact lt_irrefl _ hr
    unfold extended
    simp only [Bool.false_eq_true,if_false,Complex.inv_re]
    exact ⟨div_nonneg hr.le (Complex.normSq_nonneg _),((hv.const_mul _).const_add _).inv hi⟩
  · unfold extended
    simp only [if_true]
    refine ⟨?_,((hv.inv hn).const_mul _).const_add _⟩
    simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.inv_re]
    have ht := Complex.normSq_nonneg (variance z)
    positivity

theorem model_pos (up : Bool) (c : ℝ) : Pos (model up c) := by
  intro x hx
  cases up <;> simp only [model,Bool.false_eq_true,if_false,if_true] <;> positivity

theorem model_charted (up : Bool) (c : ℝ) : Charted (model up c) := by
  refine ⟨model_pos up c,?_⟩
  intro s
  let a := model up c (exp (-2*s))
  have ha : 0 < a := model_pos up c _ (exp_pos _)
  let f := fun z => (1 + extended up c z / a)⁻¹
  have hf (z : ℂ) (hz : z ∈ disk s) : DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ 1 := by
    obtain ⟨hr,hd⟩ := extended_good up c hz
    have hn : 1 ≤ ‖1+extended up c z / a‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      rw [Complex.add_re,Complex.one_re,Complex.div_ofReal_re]
      exact le_add_of_nonneg_right (div_nonneg hr ha.le)
    have he := norm_pos_iff.mp (zero_lt_one.trans_le hn)
    unfold f
    rw [norm_inv]
    exact ⟨((hd.div_const _).const_add _).inv he,inv_le_one_of_one_le₀ hn⟩
  have hd : DifferentiableOn ℂ f (disk s) := fun z hz => (hf _ hz).1.differentiableWithinAt
  refine ⟨f,hd.analyticOnNhd Metric.isOpen_ball,fun z hz => (hf _ hz).2,?_⟩
  intro x _
  simp only [f,extended_real,a,Complex.ofReal_inv,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_div]

def logistic (c s : ℝ) := 1 / (1 + exp (-2*(s-c)))

def oriented (up : Bool) (c s : ℝ) := if up then logistic c s else 1-logistic c s

theorem model_energy (up : Bool) (c : ℝ) :
    energy (model up c) =
      if up then fun s => log (1+exp (2*(s-c))) / 2
      else fun s => -log (1+exp (-2*(s-c))) / 2 := by
  funext s
  cases up
  · simp only [energy,model,Bool.false_eq_true,if_false,log_inv,← exp_add]
    ring_nf
  · simp only [energy,model,if_true,← exp_neg,← exp_add]
    ring_nf

theorem model_slope (up : Bool) (c : ℝ) :
    slope (model up c) = oriented up c := by
  funext s
  have hh (d : ℝ) := (((((hasDerivAt_id' s).sub_const c).const_mul d).exp).const_add 1).log
    (by positivity : 1+exp (d*(s-c)) ≠ 0)
  rw [slope,model_energy]
  cases up
  · simp only [oriented,logistic,Bool.false_eq_true,if_false]
    have h := ((hh (-2)).neg.div_const 2).deriv
    simp only [Pi.neg_apply] at h
    rw [h]
    field_simp
    ring
  · simp only [oriented,logistic,if_true]
    rw [((hh 2).div_const 2).deriv,neg_mul,exp_neg]
    field_simp
    ring

theorem logistic_diff (c s : ℝ) :
    HasDerivAt (logistic c) (2*logistic c s * (1-logistic c s)) s := by
  have hd := ((((hasDerivAt_id' s).sub_const c).const_mul (-2:ℝ)).exp).const_add 1
  have hn : 1+exp (-2*(s-c)) ≠ 0 := by positivity
  convert (hasDerivAt_const s (1:ℝ)).div hd hn using 1
  unfold logistic
  field_simp
  ring

assert_kernel_only model_slope
assert_kernel_only model_charted
assert_kernel_only logistic_diff
end TetraStereo.Engine.RingSaddle.Profile
end
