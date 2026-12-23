import TetraStereo.Engine.RingRotorSplitBiasNewRDisplay

/-! # Joint certificates of positional and path accuracy -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open Spectral.Uniform (worst)
variable {M : Option ℕ} {x ε : ℝ}

def accurate (E : ScoreCurve (source M)) (b d : ℝ) (a : Fin (k+1) → ℝ)
    (x : ℝ) (R : Fin k → ℝ) (ε : ℝ) := {ω |
  positioned E b d a x R ε ω ∧ ∀ i, ∀ s ∈ Icc (leftProbes a x i) (rightProbes a x i),
    |E.error (leftProbes a x i) (rightProbes a x i) (R i) s ω| < ε}

theorem accurate_mono (E : ScoreCurve (source M)) (R : Fin k → ℝ) :
    Monotone (accurate E b d a x R) := by
  rintro ε δ h ω ⟨⟨p,hp,hj,hu⟩,he⟩
  exact ⟨⟨p,fun i hi => ⟨(hp i hi).1,(hp i hi).2.1,(hp i hi).2.2.trans_le h⟩,hj,hu⟩,
    fun i s hs => (he i s hs).trans_le h⟩

theorem inaccurate (E : ScoreCurve (source M)) (R : Fin k → ℝ)
    (hp : ScoreCurve.Probes (b*x) (d*x) (leftProbes a x) (rightProbes a x)) (he : 0 < ε) :
    source M (accurate E b d a x R ε)ᶜ ≤
      source M {ω | ¬ positioned E b d a x R ε ω} +
        (∑ i, E.risk (leftProbes a x i) (rightProbes a x i) (R i)) /
        ENNReal.ofReal (ε^2) := by
  let T := fun i => worst (E.error (leftProbes a x i) (rightProbes a x i) (R i))
    (leftProbes a x i) (rightProbes a x i)
  have hm (i) := E.worst_ae (hp.lt i) (R i)
  have hu : AEMeasurable (fun ω => ∑ i, T i ω) (source M) :=
    Finset.aemeasurable_fun_sum _ (fun i _ => hm i)
  have hd := meas_ge_le_lintegral_div hu (ENNReal.ofReal_pos.mpr (pow_pos he 2)).ne'
    ENNReal.ofReal_ne_top
  rw [lintegral_finset_sum' _ (fun i _ => hm i)] at hd
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl hd))
  intro ω hw
  by_cases h : positioned E b d a x R ε ω
  · right
    by_contra hbad
    refine hw ⟨h,fun i s hs => ?_⟩
    by_contra! he'
    apply hbad
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => T i ω)
      (fun _ _ => zero_le _) (Finset.mem_univ i))
    refine le_iSup_of_le s (le_iSup_of_le hs (ENNReal.ofReal_le_ofReal ?_))
    rw [← sq_abs (E.error _ _ _ _ _)]
    exact pow_le_pow_left₀ he.le he' _
  exact Or.inl h

assert_kernel_only inaccurate
end TetraStereo.Engine.RingSaddle.Vary.Anchor
