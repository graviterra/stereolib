import TetraStereo.KernelOnly
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Times of opposite extrema at range one

The hypotheses isolate the stochastic inputs. The two conditional exit identities
are used after integration. Adding them cancels the current position. The earlier
extremum then has a law given by an independent uniform square times the later
time. The square martingale identities in the final theorem concern the two
reflected drawdowns, each stopped at range one.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace TetraStereo.Engine.RingSaddle.SplitTime

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def earlier (x y : Ω → ℝ) (ω : Ω) := min (x ω) (y ω)
def later (x y : Ω → ℝ) (ω : Ω) := max (x ω) (y ω)

def scaleTime (τ : Ω → ℝ) (p : ℝ × Ω) := p.1 ^ 2 * τ p.2

/-- Mean of the earlier time assuming just the equality of laws. -/
theorem mean_of_scaled_law {σ τ : Ω → ℝ} (hs : Measurable σ) (ht : Measurable τ)
    (h : μ.map σ = ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ).map (scaleTime τ)) :
    (∫ ω, σ ω ∂μ) = (∫ ω, τ ω ∂μ) / 3 := by
  have hm : Measurable (scaleTime τ) :=
    (measurable_fst.pow_const 2).mul (ht.comp measurable_snd)
  have hc : ∫ c in Ioc (0 : ℝ) 1, c ^ 2 = 1 / 3 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
    norm_num
  calc
    _ = ∫ t : ℝ, t ∂(μ.map σ) := (integral_map hs.aemeasurable
      (f := fun t : ℝ => t) measurable_id.aestronglyMeasurable).symm
    _ = ∫ p, scaleTime τ p ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) := by
      rw [h]
      exact integral_map hm.aemeasurable (f := fun t : ℝ => t) measurable_id.aestronglyMeasurable
    _ = _ := by
      rw [show scaleTime τ = fun p : ℝ × Ω => p.1 ^ 2 * τ p.2 from rfl,
        integral_prod_mul (fun c : ℝ => c ^ 2) τ, hc]
      ring

/-- Stopped drawdown and drawup at a deterministic time u are D and U.
The set H marks terminal upper attainment. The two exit identities below
include their terminal contributions for paths already stopped by u. -/
theorem earlier_cdf {x y D U : Ω → ℝ} {H : Set Ω} (u : ℝ)
    (hy : Measurable y) (hH : MeasurableSet H)
    (hd : Integrable D μ) (hu : Integrable U μ)
    (hxExit : μ.real {ω | x ω ≤ u} =
      (∫ ω, D ω ∂μ) + μ.real ({ω | later x y ω ≤ u} ∩ H))
    (hyExit : μ.real {ω | y ω ≤ u} =
      (∫ ω, U ω ∂μ) + μ.real ({ω | later x y ω ≤ u} \ H)) :
    μ.real {ω | earlier x y ω ≤ u} = ∫ ω, D ω + U ω ∂μ := by
  have h := measureReal_union_add_inter (μ := μ) (s := {ω | x ω ≤ u})
    (t := {ω | y ω ≤ u}) (measurableSet_le hy measurable_const)
  have he : {ω | x ω ≤ u} ∪ {ω | y ω ≤ u} = {ω | earlier x y ω ≤ u} := by
    ext ω
    simp only [mem_union, mem_setOf_eq, earlier, min_le_iff]
  have hl : {ω | x ω ≤ u} ∩ {ω | y ω ≤ u} = {ω | later x y ω ≤ u} := by
    ext ω
    simp only [mem_inter_iff, mem_setOf_eq, later, max_le_iff]
  rw [he, hl, hxExit, hyExit] at h
  rw [integral_add hd hu]
  linarith only [h, measureReal_inter_add_diff (μ := μ)
    (s := {ω | later x y ω ≤ u}) hH]

/-- Scaling of first range-attainment probabilities identifies the complete
law of the earlier extremum. The uniform variable lives on a product space.
This is an equality in distribution, with no independence assumption about
the two extremum times on the original space. -/
theorem earlier_law {x y : Ω → ℝ} {D U : ℝ → Ω → ℝ} {H : Set Ω}
    (hx : Measurable x) (hy : Measurable y) (hH : MeasurableSet H)
    (hd : ∀ u, Integrable (D u) μ) (hu : ∀ u, Integrable (U u) μ)
    (hxExit : ∀ u, μ.real {ω | x ω ≤ u} =
      (∫ ω, D u ω ∂μ) + μ.real ({ω | later x y ω ≤ u} ∩ H))
    (hyExit : ∀ u, μ.real {ω | y ω ≤ u} =
      (∫ ω, U u ω ∂μ) + μ.real ({ω | later x y ω ≤ u} \ H))
    (hbound : ∀ u, ∀ᵐ ω ∂μ, D u ω + U u ω ∈ Icc (0 : ℝ) 1)
    (hscale : ∀ u, ∀ c ∈ Ioc (0 : ℝ) 1,
      μ.real {ω | c ≤ D u ω + U u ω} = μ.real {ω | c ^ 2 * later x y ω ≤ u}) :
    μ.map (earlier x y) =
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ).map (scaleTime (later x y)) := by
  have hm : Measurable (scaleTime (later x y)) :=
    (measurable_fst.pow_const 2).mul ((hx.max hy).comp measurable_snd)
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply (show Measurable (earlier x y) from hx.min hy) measurableSet_Iic,
      Measure.map_apply hm measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let s := scaleTime (later x y) ⁻¹' Iic u
  have hs : MeasurableSet s := hm measurableSet_Iic
  change μ.real {ω | earlier x y ω ≤ u} =
    (((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) s).toReal
  rw [earlier_cdf u hy hH (hd u) (hu u) (hxExit u) (hyExit u),
      Measure.prod_apply hs, ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
        (Filter.Eventually.of_forall (fun _ => measure_lt_top μ _))]
  have hr : Integrable (fun ω => D u ω + U u ω) μ := (hd u).add (hu u)
  rw [hr.integral_eq_integral_Ioc_meas_le (M := 1)
    ((hbound u).mono fun _ h => h.1) ((hbound u).mono fun _ h => h.2)]
  exact setIntegral_congr_fun measurableSet_Ioc (fun c hc => hscale u c hc)

/-- Itô applied to each reflected square gives the two equalities of means.
At the stop one terminal drawdown is zero and the other is one. -/
theorem range_time_mean {τ d b : Ω → ℝ}
    (hd : Integrable (fun ω => d ω ^ 2) μ) (hb : Integrable (fun ω => b ω ^ 2) μ)
    (hstopD : (∫ ω, d ω ^ 2 ∂μ) = ∫ ω, τ ω ∂μ)
    (hstopB : (∫ ω, b ω ^ 2 ∂μ) = ∫ ω, τ ω ∂μ)
    (hend : ∀ᵐ ω ∂μ, (d ω = 0 ∧ b ω = 1) ∨ (d ω = 1 ∧ b ω = 0)) :
    (∫ ω, τ ω ∂μ) = 1 / 2 := by
  have he : (∫ ω, d ω ^ 2 + b ω ^ 2 ∂μ) = 1 := by
    calc
      _ = ∫ _ : Ω, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hend] with ω h
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
      _ = 1 := by simp
  rw [integral_add hd hb, hstopD, hstopB] at he
  linarith

/-- Symmetry of the two retrospective times plus the preceding laws gives
the lengths 1/6 (earlier), 1/3 (one record) and 1/2 (later). -/
theorem timing_means {x y : Ω → ℝ} (hx : Measurable x) (hy : Measurable y)
    (ix : Integrable x μ) (iy : Integrable y μ)
    (hsym : (∫ ω, x ω ∂μ) = ∫ ω, y ω ∂μ)
    (hτ : (∫ ω, later x y ω ∂μ) = 1 / 2)
    (hlaw : μ.map (earlier x y) =
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ).map (scaleTime (later x y))) :
    (∫ ω, earlier x y ω ∂μ) = 1 / 6 ∧ (∫ ω, x ω ∂μ) = 1 / 3 ∧
    (∫ ω, y ω ∂μ) = 1 / 3 := by
  have he := mean_of_scaled_law (show Measurable (earlier x y) from hx.min hy)
    (show Measurable (later x y) from hx.max hy) hlaw
  have hsum : (∫ ω, earlier x y ω ∂μ) + (∫ ω, later x y ω ∂μ) =
      (∫ ω, x ω ∂μ) + (∫ ω, y ω ∂μ) := by
    have ie : Integrable (earlier x y) μ := ix.inf iy
    have il : Integrable (later x y) μ := ix.sup iy
    rw [← integral_add ie il, ← integral_add ix iy]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun ω => min_add_max (x ω) (y ω)))
  constructor
  · linarith
  constructor <;> linarith

/-- Combined implication from integrated exit identities, scaling, reflection
and the two stopped square identities. Here x and y are the final times of
the maximum and minimum, D and U the stopped drawdown and drawup (extended
by zero to negative times), and d and b their terminal values. -/
theorem stopped_timing_law {x y d b : Ω → ℝ} {D U : ℝ → Ω → ℝ} {H : Set Ω}
    (hx : Measurable x) (hy : Measurable y) (hH : MeasurableSet H)
    (ix : Integrable x μ) (iy : Integrable y μ)
    (hsym : (∫ ω, x ω ∂μ) = ∫ ω, y ω ∂μ)
    (hd : ∀ u, Integrable (D u) μ) (hu : ∀ u, Integrable (U u) μ)
    (hxExit : ∀ u, μ.real {ω | x ω ≤ u} =
      (∫ ω, D u ω ∂μ) + μ.real ({ω | later x y ω ≤ u} ∩ H))
    (hyExit : ∀ u, μ.real {ω | y ω ≤ u} =
      (∫ ω, U u ω ∂μ) + μ.real ({ω | later x y ω ≤ u} \ H))
    (hbound : ∀ u, ∀ᵐ ω ∂μ, D u ω + U u ω ∈ Icc (0 : ℝ) 1)
    (hscale : ∀ u, ∀ c ∈ Ioc (0 : ℝ) 1,
      μ.real {ω | c ≤ D u ω + U u ω} = μ.real {ω | c ^ 2 * later x y ω ≤ u})
    (id₂ : Integrable (fun ω => d ω ^ 2) μ) (ib₂ : Integrable (fun ω => b ω ^ 2) μ)
    (hstopD : (∫ ω, d ω ^ 2 ∂μ) = ∫ ω, later x y ω ∂μ)
    (hstopB : (∫ ω, b ω ^ 2 ∂μ) = ∫ ω, later x y ω ∂μ)
    (hend : ∀ᵐ ω ∂μ, (d ω = 0 ∧ b ω = 1) ∨ (d ω = 1 ∧ b ω = 0)) :
    (∫ ω, later x y ω ∂μ) = 1 / 2 ∧
    (∫ ω, earlier x y ω ∂μ) = 1 / 6 ∧ (∫ ω, x ω ∂μ) = 1 / 3 ∧
    (∫ ω, y ω ∂μ) = 1 / 3 := by
  have ht := range_time_mean id₂ ib₂ hstopD hstopB hend
  exact ⟨ht, timing_means hx hy ix iy hsym ht
    (earlier_law hx hy hH hd hu hxExit hyExit hbound hscale)⟩

assert_kernel_only earlier_law
assert_kernel_only range_time_mean
assert_kernel_only timing_means
assert_kernel_only stopped_timing_law

end TetraStereo.Engine.RingSaddle.SplitTime
