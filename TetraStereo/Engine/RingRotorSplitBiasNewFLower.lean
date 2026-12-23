import TetraStereo.Engine.RingRotorSplitBiasNewFScale

/-! # Uniform two-point lower bound for every measurable estimator -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

def absRisk (s b : ι → ℝ) (t : ℝ) (g : (ι → ℝ) → ℝ) :=
  ∫⁻ x, ENNReal.ofReal |g x - t| ∂P.panel s b t

variable [IsProbabilityMeasure P.law]

private theorem tail_lower (s b : ι → ℝ) (t : ℝ) {g : (ι → ℝ) → ℝ}
    (hg : Measurable g) {a : ℝ} (ha : 0 ≤ a) {A : Set (ι → ℝ)}
    (hp : 1/4 ≤ (P.panel s b t).real A) (hf : ∀ x ∈ A, a/2 ≤ |g x - t|) :
    ENNReal.ofReal (a/8) ≤ P.absRisk s b t g := by
  have he : a/8 = a/2*(1/4) := by ring
  rw [he,ENNReal.ofReal_mul (by positivity)]
  apply le_trans _ (mul_meas_ge_le_lintegral (μ := P.panel s b t)
    (f := fun x => ENNReal.ofReal |g x - t|) (by fun_prop) (ENNReal.ofReal (a/2)))
  refine mul_le_mul_of_nonneg_left (le_trans (ENNReal.ofReal_le_ofReal hp) ?_) (zero_le _)
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact measure_mono fun x hx => ENNReal.ofReal_le_ofReal (hf x hx)

theorem risk_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {ι : Type} [Fintype ι] {s : ι → ℝ}, (∀ i, 0 ≤ s i) → ∀ (b : ι → ℝ)
      (m ρ : ℝ), 0 < ρ → ρ ≤ m → P.energy s b ρ = 1 →
      ∀ g : (ι → ℝ) → ℝ, Measurable g →
      ∃ t : ℝ, |t| ≤ m ∧ ENNReal.ofReal (c*ρ) ≤ P.absRisk s b t g := by
  let C := max P.upperConstant 1
  have hC : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  have hc : Continuous (fun x : ℝ => 4*(C * x^P.κ)) :=
    continuous_const.mul (continuous_const.mul (continuous_id.rpow_const
      fun _ => Or.inr P.small.le))
  have hlim : Tendsto (fun x : ℝ => 4*(C * x^P.κ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow P.small.ne'] using
      ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  obtain ⟨a,ha,h0,h1⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).and
    (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1))).exists
  refine ⟨a/8,by positivity,?_⟩
  intro ι _ s hs b m ρ hρ hm he g hg
  let A := {x | a*ρ/2 ≤ g x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hg
  have hb := P.panel_bound hs b (a*ρ) 0 hA
  rw [sub_zero] at hb
  have hE := P.energy_shrink hs b h0.le h1 ρ
  rw [he,mul_one] at hE
  have hE0 : 0 ≤ P.energy s b (a*ρ) := Finset.sum_nonneg fun i _ => cost_nonneg (hs i) _ _
  have hb' : P.upperConstant * P.energy s b (a*ρ) ≤ C*a^P.κ :=
    mul_le_mul (le_max_left _ _) hE hE0 hC
  rw [show a/8*ρ = a*ρ/8 by ring]
  by_cases hp : 1/4 ≤ (P.panel s b 0).real A
  · refine ⟨0,by simpa using hρ.le.trans hm,
      P.tail_lower s b 0 hg (by positivity) hp ?_⟩
    intro x hx
    rw [sub_zero]
    exact le_trans hx (le_abs_self _)
  · have hq : 1/4 ≤ (P.panel s b (a*ρ)).real Aᶜ := by
      rw [probReal_compl_eq_one_sub hA]
      linarith
    refine ⟨a*ρ,by rw [abs_of_pos (by positivity)]; exact (mul_le_of_le_one_left hρ.le h1).trans hm,
      P.tail_lower s b (a*ρ) hg (by positivity) hq ?_⟩
    intro x hx
    change ¬ a*ρ/2 ≤ g x at hx
    linarith [neg_le_abs (g x-a*ρ)]

assert_kernel_only risk_lower
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
