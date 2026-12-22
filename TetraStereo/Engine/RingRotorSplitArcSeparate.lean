import TetraStereo.Engine.RingRotorSplitArcEntire
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Separating square summable switch lists from countably many comparisons -/
set_option autoImplicit false
noncomputable section
open Filter Complex Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Spectrum

def Good (r : ℕ → ℝ) := (∀ i, 0 < r i) ∧ StrictAnti r ∧ Summable (fun i => (r i)^2)

variable {r u : ℕ → ℝ} {s t : ℝ}

def omitFirst (r : ℕ → ℝ) := fun i => r (i+1)

lemma Good.rest (hr : Good r) : Good (omitFirst r) :=
  ⟨fun i => hr.1 (i+1),fun _ _ h => hr.2.1 (Nat.succ_lt_succ h),(summable_nat_add_iff 1).mpr hr.2.2⟩

def curve (s : ℝ) (r : ℕ → ℝ) (z : ℂ) := exp (z*s) * prod r z

lemma strip (s : ℝ) (hr : Good r) (z : ℂ) :
    curve s r z = cosh (z*r 0) * curve s (omitFirst r) z := by
  have e : prod r z = cosh (z*r 0) * prod (omitFirst r) z :=
    tprod_eq_zero_mul' (f := fun i => cosh (z*r i)) (multiply hr.rest.2.2 z)
  unfold curve
  rw [e, mul_left_comm]

def probe (n : ℕ) : ℝ := 1/((n:ℝ)+1)
lemma probe_pos (n : ℕ) : 0 < probe n := by unfold probe; positivity

lemma interpolate (hr : Good r) (hu : Good u)
    (h : ∀ n, curve s r (probe n) = curve t u (probe n)) : curve s r = curve t u := by
  have hd (x : ℝ) {w : ℕ → ℝ} (hw : Good w) : AnalyticOnNhd ℂ (curve x w) univ :=
    analyticOnNhd_univ_iff_differentiable.mpr
      (Differentiable.mul (by fun_prop) (entire hw.2.2))
  apply (hd s hr).eq_of_frequently_eq (z₀ := 0) (hd t hu)
  have ht : Tendsto (fun n => (probe n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa [Function.comp_def,probe] using
        (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · exact ofReal_ne_zero.mpr (probe_pos n).ne'
  exact ht.frequently (Eventually.of_forall h).frequently

lemma initial (hr : Good r) (hu : Good u) (h : curve s r = curve t u) : r 0 ≤ u 0 := by
  by_contra! hlt
  let a := Real.pi/2 / r 0
  have hp := hr.1 0
  have h₁ : 0 < a := by unfold a; positivity
  have h₂ : a * r 0 = Real.pi/2 := div_mul_cancel₀ _ hp.ne'
  have hc (x : ℝ) : cosh (a*I*x) = Real.cos (a*x) := by
    rw [mul_right_comm, cosh_mul_I, ofReal_cos, ofReal_mul]
  have hz : curve t u (a*I) = 0 := by
    rw [← h,strip s hr,hc,h₂,Real.cos_pi_div_two,ofReal_zero,zero_mul]
  apply mul_ne_zero (exp_ne_zero _) (nonzero hu.2.2 _) hz
  intro i
  rw [hc,ofReal_ne_zero]
  refine (Real.cos_pos_of_mem_Ioo ⟨?_,?_⟩).ne'
  · have he := mul_pos h₁ (hu.1 i)
    linarith [Real.pi_pos]
  · exact (mul_lt_mul_of_pos_left
      ((hu.2.1.antitone (Nat.zero_le i)).trans_lt hlt) h₁).trans_eq h₂

theorem recover (hr : Good r) (hu : Good u)
    (h : ∀ n, curve s r (probe n) = curve t u (probe n)) : r = u := by
  funext i
  induction i generalizing r u with
  | zero =>
    have he := interpolate hr hu h
    exact le_antisymm (initial hr hu he) (initial hu hr he.symm)
  | succ i ih =>
    have he := interpolate hr hu h
    have hx := le_antisymm (initial hr hu he) (initial hu hr he.symm)
    refine ih hr.rest hu.rest fun n => ?_
    have hh := h n
    rw [strip s hr,strip t hu,hx] at hh
    exact mul_left_cancel₀ (by rw [← ofReal_mul,← ofReal_cosh,ofReal_ne_zero]
                               exact (Real.cosh_pos _).ne') hh

assert_kernel_only recover
end TetraStereo.Engine.RingSaddle.Spectrum
