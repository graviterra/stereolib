import TetraStereo.Engine.RingRotorSplitBiasNewRSpan

/-! # Pointwise extension of a two-probe approximation through the adjacent plateaux -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)

open Uniform (worst)
variable {a b : ℝ}

def margin (l r c : ℝ) := exp (l-c) + exp (c-r)

def penalty (a b δ : ℝ) (w : Ω) := ENNReal.ofReal ((δ * E.Z a w)^2) +
  ENNReal.ofReal ((δ * E.Z b w)^2)

theorem triple (x y z : ℝ) {u v w : ℝ≥0∞} (hx : ENNReal.ofReal (x^2) ≤ u)
    (hy : ENNReal.ofReal (y^2) ≤ v) (hz : ENNReal.ofReal (z^2) ≤ w) :
    ENNReal.ofReal ((x+y+z)^2) ≤ 3*(u+v+w) := by
  have he : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  norm_num
  exact mul_le_mul_right (add_le_add (add_le_add hx hy) hz) _

theorem scale_le {x y : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal ((x*y)^2) ≤ ENNReal.ofReal (y^2) := by
  rw [mul_pow]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h.1 h.2))

theorem damp {x y d : ℝ} (h : |x| ≤ d) :
    ENNReal.ofReal ((x*y)^2) ≤ ENNReal.ofReal ((d*y)^2) := by
  rw [mul_pow,mul_pow,← sq_abs x]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) h _) (sq_nonneg _))

theorem extend (ha : a ≤ l) (hb : r ≤ b) (c : ℝ) (w : Ω) :
    worst (E.error a b c) a b w ≤ 3 *
      (worst (E.error l r c) l r w + E.budget a l w + E.budget r b w +
        E.penalty a b (margin l r c) w) := by
  refine iSup_le fun x => iSup_le fun hx => ?_
  let A := leftWeight (x-c)
  let B := rightWeight (x-c)
  obtain ⟨hA,hB⟩ := weight_bounds (x-c)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := weight_endpoints (x-c)
  by_cases hl : x < l
  · have hd : exp (x-c) ≤ margin l r c :=
      (exp_le_exp.mpr (show x-c ≤ l-c by linarith)).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    have he : E.error a b c x w =
        (E.Z x w-E.Z a w)+(1-A)*E.Z a w+(-B)*E.Z b w := by unfold error A B; ring
    rw [he]
    have hu : |1-A| ≤ margin l r c := by rw [abs_of_nonneg (sub_nonneg.mpr hA.2)]; exact h₃.trans hd
    have hv : |-B| ≤ margin l r c := by rw [abs_neg,abs_of_nonneg hB.1]; exact h₁.trans hd
    apply (triple _ _ _ (E.simultaneous ⟨hx.1,hl.le⟩ (left_mem_Icc.mpr ha) w)
      (damp hu) (damp hv)).trans
    rw [add_assoc]
    unfold penalty
    gcongr
    exact le_trans (le_add_of_nonneg_left (zero_le _)) (le_add_of_nonneg_right (zero_le _))
  by_cases hr : r < x
  · have hd : exp (-(x-c)) ≤ margin l r c :=
      (exp_le_exp.mpr (by linarith : -(x-c) ≤ c-r)).trans
        (le_add_of_nonneg_left (exp_pos _).le)
    have he : E.error a b c x w =
        (E.Z x w-E.Z b w)+(-A)*E.Z a w+(1-B)*E.Z b w := by unfold error A B; ring
    rw [he]
    have hu : |-A| ≤ margin l r c := by rw [abs_neg,abs_of_nonneg hA.1]; exact h₂.trans hd
    have hv : |1-B| ≤ margin l r c := by rw [abs_of_nonneg (sub_nonneg.mpr hB.2)]; exact h₄.trans hd
    apply (triple _ _ _ (E.simultaneous ⟨hr.le,hx.2⟩ (right_mem_Icc.mpr hb) w)
      (damp hu) (damp hv)).trans
    rw [add_assoc]
    unfold penalty
    gcongr
    exact le_add_of_nonneg_left (zero_le _)
  have he : E.error a b c x w =
      E.error l r c x w+A*(E.Z l w-E.Z a w)+B*(E.Z r w-E.Z b w) := by unfold error A B; ring
  rw [he]
  have hu : ENNReal.ofReal (E.error l r c x w ^ 2) ≤ worst (E.error l r c) l r w :=
    le_iSup_of_le x (le_iSup_of_le (show x ∈ Icc l r from ⟨not_lt.mp hl,not_lt.mp hr⟩) le_rfl)
  refine (triple _ _ _ hu ((scale_le hA).trans (E.simultaneous (right_mem_Icc.mpr ha)
    (left_mem_Icc.mpr ha) w)) ((scale_le hB).trans (E.simultaneous (left_mem_Icc.mpr hb)
    (right_mem_Icc.mpr hb) w))).trans ?_
  exact mul_le_mul_right (le_add_of_nonneg_right (zero_le _)) _

assert_kernel_only extend
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
