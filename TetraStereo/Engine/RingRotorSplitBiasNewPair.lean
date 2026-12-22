import TetraStereo.Engine.RingRotorSplitBiasNewMixed

/-! # Likelihood on the space of observations of the full curve and time -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x y : ℝ}

abbrev PairObs := (Ioi (0:ℝ) → ℝ) × ℝ

def pairRead (ω : BrownianPath) : PairObs := (rangeCurve ω,minimumTime ω)
def pairOffset (p : PairObs) :=
  limsup (fun n => horizon n - p.1 ⟨horizon n,horizon_pos n⟩) atTop
def pairWeight (x y : ℝ) (p : PairObs) := changeTerm x y (pairOffset p) p.2

theorem pairOffset_meas : Measurable pairOffset :=
  Measurable.limsup (f := fun n (p : PairObs) => horizon n - p.1 ⟨horizon n,horizon_pos n⟩)
    fun _ => measurable_const.sub ((measurable_pi_apply _).comp measurable_fst)

theorem pairWeight_meas (x y : ℝ) : Measurable (pairWeight x y) :=
  measurable_const.mul ((measurable_const.mul pairOffset_meas).add
    (measurable_const.mul measurable_snd)).neg.exp

theorem pairWeight_pos (hx : 0 < x) (hy : 0 < y) (p : PairObs) :
    0 < pairWeight x y p := mul_pos (div_pos hy hx) (exp_pos _)

def Process.pairLaw (P : Process μ ℱ B) (x : ℝ) := (P.law x).map pairRead

theorem Process.pair_meas (P : Process μ ℱ B) (hx : 0 < x) :
    AEMeasurable pairRead (P.law x) :=
  (rangeCurve_meas.mono P.whole_sub le_rfl).aemeasurable.prodMk (P.minimum_meas hx)

theorem Process.pair_prob (P : Process μ ℱ B) (hx : 0 < x) :
    IsProbabilityMeasure (P.pairLaw x) :=
  Measure.isProbabilityMeasure_map (P.pair_meas hx)

theorem Process.pair_nonneg (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ p ∂P.pairLaw x, 0 ≤ p.2 := by
  rw [pairLaw,ae_map_iff (P.pair_meas hx) (measurableSet_le measurable_const measurable_snd)]
  exact P.minimum_pos hx

theorem Process.pair_int (P : Process μ ℱ B) (hx : 0 < x) (hy : x ≤ y) :
    Integrable (pairWeight x y) (P.pairLaw x) := by
  letI := P.pair_prob hx
  apply Integrable.of_bound (pairWeight_meas x y).aestronglyMeasurable (y/x)
  rw [pairLaw,ae_map_iff (P.pair_meas hx)
    (measurableSet_le (pairWeight_meas x y).norm measurable_const)]
  filter_upwards [P.offset_nonneg hx,P.minimum_pos hx] with ω hs ht
  change ‖pairWeight x y (pairRead ω)‖ ≤ _
  rw [Real.norm_of_nonneg (pairWeight_pos hx (hx.trans_le hy) _).le,pairWeight,changeTerm]
  exact mul_le_of_le_one_right (div_pos (hx.trans_le hy) hx).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hy) hs) (mul_nonneg (by nlinarith) ht))))

private theorem by_laplace {ν ρ : Measure PairObs} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hν : ∀ᵐ p ∂ν, 0 ≤ p.2) (hρ : ∀ᵐ p ∂ρ, 0 ≤ p.2)
    (h : ∀ A, MeasurableSet A → ∀ s : ℝ, 0 ≤ s →
      (∫ p in Prod.fst ⁻¹' A, exp (-(s*p.2)) ∂ν) =
        ∫ p in Prod.fst ⁻¹' A, exp (-(s*p.2)) ∂ρ) : ν = ρ := by
  apply Measure.ext_prod
  intro A B hA hB
  let Y := fun p : PairObs => exp (-p.2)
  let E : Set PairObs := Prod.fst ⁻¹' A
  have hm : Measurable Y := measurable_snd.neg.exp
  have hb {σ : Measure PairObs} (hp : ∀ᵐ p ∂σ, 0 ≤ p.2) :
      ∀ᵐ p ∂σ.restrict E, Y p ∈ Icc (0:ℝ) 1 :=
    ae_restrict_of_ae (hp.mono fun _ hw =>
      ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hw)⟩)
  have he : (ν.restrict E).map Y = (ρ.restrict E).map Y := by
    apply compact_power_eq hm.aemeasurable hm.aemeasurable (hb hν) (hb hρ)
    intro n
    simpa only [← mul_neg,exp_nat_mul,Y] using h A hA n (Nat.cast_nonneg n)
  have hz := hB.preimage (show Measurable (fun u : ℝ => -log u) by fun_prop)
  have hu := congrArg (fun m : Measure ℝ => m ((fun u => -log u) ⁻¹' B)) he
  dsimp only at hu
  rw [Measure.map_apply hm hz,Measure.map_apply hm hz,
    Measure.restrict_apply (hm hz),Measure.restrict_apply (hm hz)] at hu
  have he' : (Y ⁻¹' ((fun u => -log u) ⁻¹' B)) ∩ E = A ×ˢ B := by
    ext p
    simp [E,Y,and_comm]
  rwa [he'] at hu

theorem Process.pair_increasing (P : Process μ ℱ B) (hx : 0 < x) (hy : x ≤ y) :
    P.pairLaw y = (P.pairLaw x).withDensity (fun p => ENNReal.ofReal (pairWeight x y p)) := by
  have hy' := hx.trans_le hy
  letI := P.pair_prob hy'
  letI := isFiniteMeasure_withDensity (P.pair_int hx hy).lintegral_lt_top.ne
  apply by_laplace (P.pair_nonneg hy')
    ((withDensity_absolutelyContinuous _ _).ae_le (P.pair_nonneg hx))
  intro A hA s hs
  have he : Measurable (fun p : PairObs => exp (-(s*p.2))) := by fun_prop
  have hm := (pairWeight_meas x y).mul he
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (pairWeight_meas x y).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ (measurable_fst hA)]
  simp_rw [smul_eq_mul,ENNReal.toReal_ofReal (pairWeight_pos hx hy' _).le]
  rw [pairLaw,pairLaw,setIntegral_map (measurable_fst hA) he.aestronglyMeasurable (P.pair_meas hy'),
    setIntegral_map (measurable_fst hA) hm.aestronglyMeasurable (P.pair_meas hx)]
  exact (P.mixed_tilt hx hy hs (rangeCurve_meas hA)).symm

assert_kernel_only Process.pair_increasing
end TetraStereo.Engine.RingSaddle.Wiener
