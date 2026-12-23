import TetraStereo.Engine.RingRotorSplitCaptureGlobal

/-! # Decorrelation propagates to every interval containing a switch -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Spectral Spectral.Experiment Response.Clock
variable {Ω : Type} [MeasurableSpace Ω] {P : ℕ → Measure Ω} (E : ∀ n, ScoreCurve (P n))
  {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ} {v z α : ℝ} {up : Bool}

theorem Admissible_increments {K : Inverse.Curve} (ha : Admissible K) {a b : ℝ} (h : a ≤ b) :
    energy K a ≤ energy K b ∧ energy K b - energy K a ≤ b-a := by
  have hd : Differentiable ℝ (energy K) :=
    fun t => (energy_analytic ha.analytic ha.positive t).differentiableAt
  have hu : Monotone (fun y => y - energy K y) := by
    refine monotone_of_deriv_nonneg (fun x => (differentiableAt_id.sub (hd x))) fun x => ?_
    have ht : HasDerivAt (fun y => y - energy K y) (1-Profile.slope K x) x :=
      (hasDerivAt_id' x).sub (hd x).hasDerivAt
    rw [ht.deriv]
    exact sub_nonneg.mpr (ha.slope_bounds x).2
  exact ⟨monotone_of_deriv_nonneg hd (fun x => (ha.slope_bounds x).1) h,
    by linarith [show a-energy K a ≤ b-energy K b from hu h]⟩

theorem wider {ν : Measure Ω} (A : ScoreCurve ν) {a b c d : ℝ}
    (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    A.covariance a d ≤ 2*A.covariance b c := by
  obtain ⟨h₁,h₂⟩ := Admissible_increments A.good ha
  obtain ⟨h₃,h₄⟩ := Admissible_increments A.good hc
  unfold ScoreCurve.covariance mix
  have hf : exp (-(d-a)) ≥ 0 := (exp_pos _).le
  refine (div_le_self (by positivity) (le_add_of_nonneg_right hf)).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (show 1+exp (-(c-b)) ≤ 2 by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hb))])
    (by positivity)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add (exp_le_exp.mpr (by linarith))
    (exp_le_exp.mpr (by linarith))) (by norm_num)

theorem SignedTurn.decorrelate (ha : 0 < α) (h : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (ht : SignedTurn f z up)
    (hi : ∀ᶠ n in atTop, (E n).K = tail ha (S n) 0 (N n))
    {a b : ℝ} (hz : z ∈ Ioo a b) :
    Tendsto (fun n => (E n).covariance (a*L n) (b*L n)) atTop (𝓝 0) := by
  obtain ⟨l,r,hl,hr,hu,hc⟩ := ht.bracket E ha h hf hN hi (isOpen_Ioo.mem_nhds hz)
  obtain ⟨hx,hy⟩ := (Ioo_subset_Ioo_iff (hl.trans hr)).mp hu
  have he := hc.const_mul 2
  rw [mul_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => by unfold ScoreCurve.covariance mix; positivity)
    (fun n => wider (E n) (mul_le_mul_of_nonneg_right hx (h.scale n).le)
      (mul_le_mul_of_nonneg_right (hl.trans hr).le (h.scale n).le)
      (mul_le_mul_of_nonneg_right hy (h.scale n).le))

assert_kernel_only SignedTurn.decorrelate
end TetraStereo.Engine.RingSaddle.Profile.Block
