import TetraStereo.Gaussian.Heat

/-! ## Conditional Gaussian rate theorem, §§9–9.1

The test family can be all upper orthants. `radius` measures distance to zero.
The hypotheses below isolate the integrated tail estimate and a local box
expansion. Neither a signed measure before convolution nor a sign change
of the limiting transform is required. -/

open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace GaussianNoise.Heat

/-- The polynomial at the first nonvanishing order has a negative value
as soon as it is continuous, nonzero and centered under a full-support law. -/
theorem negative_coefficient {U : Type*} [MeasurableSpace U] [TopologicalSpace U]
    {γ : Measure U} [γ.IsOpenPosMeasure] {H : U → ℝ}
    (hc : Continuous H) (hi : Integrable H γ) (hn : H ≠ 0)
    (hz : ∫ u, H u ∂γ = 0) : ∃ u, H u < 0 := by
  by_contra! h
  exact hn ((hc.ae_eq_iff_eq γ continuous_const).mp
    ((integral_eq_zero_iff_of_nonneg h hi).mp hz))

def scale (d C : ℝ) (j : ℕ) (σ : ℝ) :=
  exp (-(d^2 / 2) * σ^2 - C * σ) / σ^j

/-- Absorb a polynomial prefactor and an exponential linear correction in
the quadratic speed. The proof only needs log σ ≤ σ for the lower estimate. -/
theorem rate {d c C : ℝ} {j : ℕ} {g : ℝ → ℝ} (hd : 0 < d) (hc : 0 < c)
    (lower : ∀ᶠ σ in atTop, c * scale d C j σ ≤ g σ)
    (upper : ∀ r, 0 < r → r < d → ∃ A : ℝ, 0 < A ∧
      ∀ᶠ σ in atTop, g σ ≤ A * exp (-(r^2 / 2) * σ^2)) :
    Tendsto (fun σ => log (g σ) / σ^2) atTop (𝓝 (-(d^2 / 2))) := by
  have hsq : Tendsto (fun σ : ℝ => σ ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have ht (k : ℝ) : Tendsto (fun σ : ℝ => log k / σ^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hlin : Tendsto (fun σ : ℝ => (C + j) / σ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_order]
  constructor
  · intro a ha
    have hlim : Tendsto (fun σ : ℝ => log c / σ^2 + -(d^2 / 2) - (C + j) / σ)
        atTop (𝓝 (-(d^2 / 2))) := by
      simpa using ((ht c).add_const (-(d^2 / 2))).sub hlin
    filter_upwards [lower, hlim.eventually (lt_mem_nhds ha), eventually_gt_atTop (0 : ℝ)]
        with σ hb ha' hσ
    refine lt_of_lt_of_le ha' ?_
    have hh := log_le_log (by unfold scale; positivity) hb
    unfold scale at hh
    rw [log_mul hc.ne' (by positivity), log_div (by positivity) (by positivity),
        log_exp, log_pow] at hh
    have hj := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hσ) (Nat.cast_nonneg (α := ℝ) j)
    change log c / σ^2 + -(d^2 / 2) - (C + j) / σ ≤ _
    field_simp
    linarith
  · intro b hb
    have hc' : Tendsto (fun r : ℝ => -(r^2 / 2)) (𝓝[<] d) (𝓝 (-(d^2 / 2))) :=
      (show Continuous (fun r : ℝ => -(r^2 / 2)) by fun_prop).continuousWithinAt
    have hr : ∀ᶠ r : ℝ in 𝓝[<] d, 0 < r := (lt_mem_nhds hd).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hr₀, hr₁, hr₂⟩ := (hr.and ((show ∀ᶠ r in 𝓝[<] d, r < d from
      self_mem_nhdsWithin).and (hc'.eventually (gt_mem_nhds hb)))).exists
    obtain ⟨A, hA, hh⟩ := upper r hr₀ hr₁
    have hlim : Tendsto (fun σ : ℝ => log A / σ^2 + -(r^2 / 2)) atTop (𝓝 (-(r^2 / 2))) := by
      simpa using (ht A).add_const (-(r^2 / 2))
    filter_upwards [lower, hh, hlim.eventually (gt_mem_nhds hr₂), eventually_gt_atTop (0 : ℝ)]
        with σ hl hu hb' hσ
    refine lt_of_le_of_lt ?_ hb'
    have hp : 0 < c * scale d C j σ := by unfold scale; positivity
    have hh' := log_le_log (hp.trans_le hl) hu
    rw [log_mul hA.ne' (by positivity), log_exp] at hh'
    change _ ≤ log A / σ^2 + -(r^2 / 2)
    field_simp
    linarith

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {tests : Set (Set E)}
  {f : E → ℝ} {F : ℝ → E → ℝ} {radius : E → ℝ}

/-- If the signed density is uniformly negative on a box, integrate that
bound and compare every probability measure using its nonnegative box mass. -/
theorem box_error {m : ℕ} {S : Set E} (hf : Integrable f μ)
    (ht : ∀ S ∈ tests, MeasurableSet S) (hm : ∫ x, f x ∂μ = 1)
    (hs : Box tests m S) (hms : MeasurableSet S) (hv : 0 < μ.real S) (hfin : μ S ≠ ∞)
    {w : ℝ} (hw : ∀ x ∈ S, μ.real S * f x ≤ -w) :
    w / 2 ^ m ≤ error μ f tests ∧ error μ f tests ≤ negMass μ f := by
  have hi : (∫ x in S, f x ∂μ) ≤ -w := by
    have h := setIntegral_mono_on hf.integrableOn (integrableOn_const hfin) hms
      (g := fun _ => -w / μ.real S) (fun x hx => (le_div_iff₀ hv).mpr (by
        rw [mul_comm]; exact hw x hx))
    rw [setIntegral_const, smul_eq_mul, mul_div_cancel₀ _ hv.ne'] at h
    exact h
  have hn := normalize hf hm ht
  refine ⟨le_csInf ⟨_, hn⟩ ?_, csInf_le ⟨0, fun _ h => h.1⟩ hn⟩
  intro b hb
  obtain ⟨_, ν, hν, hu⟩ := hb
  have h := (abs_le.mp (corners hs ht hf hu).2).1
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ m)]
  linarith [measureReal_nonneg (μ := ν) (s := S)]

#print axioms negative_coefficient
#print axioms rate
#print axioms box_error
end GaussianNoise.Heat
