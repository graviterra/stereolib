import TetraStereo.Engine.RingRotorSplitMatrixAngleCrossing

/-! # The uncapped count is the cardinality of a finite zero set almost surely -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (energy Admissible energy_analytic)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (E : ScoreCurve μ)
  {s t d : ℝ}

def places (E : ScoreCurve μ) (s t : ℝ) (ω : Ω) :=
  {x ∈ Ioo s t | E.Z x ω = 0}

variable [IsProbabilityMeasure μ]

theorem finite_places (h : s < t) :
    ∀ᵐ ω ∂μ, (E.places s t ω).Finite ∧
      E.zeroCount s t ω = (E.places s t ω).ncard := by
  classical
  filter_upwards [E.count_finite h] with ω hw
  have hb (A : Set ℝ) (hA : A ⊆ E.places s t ω) (hf : A.Finite) :
      (A.ncard : ℝ≥0∞) ≤ E.zeroCount s t ω := by
    rw [ncard_eq_toFinset_card _ hf]
    exact le_iSup_of_le hf.toFinset (le_iSup_of_le (fun _ hx => hA (hf.mem_toFinset.mp hx)) le_rfl)
  have hh : (E.places s t ω).Finite := by
    by_contra hinf
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hw.ne
    obtain ⟨A,hA,hf,he⟩ := Set.Infinite.exists_subset_ncard_eq hinf n
    exact hn.not_ge (he ▸ hb A hA hf)
  refine ⟨hh,le_antisymm (iSup_le fun A => iSup_le fun hA => ?_) (hb _ Subset.rfl hh)⟩
  have hs : (↑A : Set ℝ) ⊆ E.places s t ω := fun x hx => hA x hx
  have hx := ncard_le_ncard hs hh
  rw [Set.ncard_coe_finset] at hx
  exact_mod_cast hx

theorem places_mean (h : s < t) :
    (∫ ω, ((E.places s t ω).ncard : ℝ) ∂μ) = ∫ x in s..t, E.pace x := by
  have hn : 0 ≤ ∫ x in s..t, E.pace x :=
    intervalIntegral.integral_nonneg h.le (fun _ _ => div_nonneg (sqrt_nonneg _) pi_pos.le)
  have hi := integral_toReal (E.count_meas h) (E.count_finite h)
  rw [E.rice h,ENNReal.toReal_ofReal hn] at hi
  refine Eq.trans (integral_congr_ae ?_) hi
  filter_upwards [E.finite_places h] with ω hw
  simp only [hw.2,ENNReal.toReal_natCast]

theorem hit_le_mean (h : s < t) :
    μ.real {ω | ∃ x ∈ Ioo s t, E.Z x ω = 0} ≤ ∫ x in s..t, E.pace x := by
  have hb := mul_meas_ge_le_lintegral₀ (E.count_meas h) 1
  rw [one_mul,E.rice h] at hb
  have hn : 0 ≤ ∫ x in s..t, E.pace x :=
    intervalIntegral.integral_nonneg h.le (fun _ _ => div_nonneg (sqrt_nonneg _) pi_pos.le)
  rw [← ENNReal.toReal_ofReal hn]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono ?_).trans hb)
  rintro ω ⟨x,hx,hz⟩
  change 1 ≤ E.zeroCount s t ω
  exact le_iSup_of_le ({x} : Finset ℝ) (le_iSup_of_le (by simpa using And.intro hx hz) (by simp))

assert_kernel_only finite_places
assert_kernel_only places_mean
assert_kernel_only hit_le_mean
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
