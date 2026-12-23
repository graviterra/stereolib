import TetraStereo.Engine.RingRotorSplitCaptureTest

/-! # Two independent Poisson counts from one observed molecular trace -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance poissonTestSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance poissonTestBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor

open Spectral

def matchSize (k : ℕ) : BoundedContinuousFunction Packet ℝ :=
  ⟨⟨fun p => if p.1 = k then 1 else 0,
    (continuous_of_discreteTopology (f := fun i : ℕ => if i = k then (1:ℝ) else 0)).comp
      continuous_fst⟩, by
    refine ⟨1, fun x y => ?_⟩
    rw [Real.dist_eq]
    change |(if x.1 = k then 1 else 0:ℝ) - (if y.1 = k then 1 else 0)| ≤ 1
    split_ifs <;> norm_num⟩

theorem Process.split_expectation (H : Process ν ℱ B) (hb : 0 < b) (hd : b < d) (j k : ℕ) :
    (∫ ω, matchSize (k+j) (marks (track B ω) b d) * binProb j (marks (track B ω) b d) ∂ν) =
      Switch.mass (log (d/b)/2) j * Switch.mass (log (d/b)/2) k := by
  let E := {ω | (marks (track B ω) b d).1 = k+j}
  have hm : NullMeasurableSet E ν :=
    (H.marks_meas hd.le (H.strict_tables hb hd)).fst.nullMeasurableSet_preimage
      (measurableSet_singleton (k+j))
  let c : ℝ := (k+j).choose j * (1/2:ℝ)^(k+j)
  have he (ω) : matchSize (k+j) (marks (track B ω) b d) * binProb j (marks (track B ω) b d) =
      E.indicator (fun _ => c) ω := by
    by_cases h : (marks (track B ω) b d).1 = k+j
    · rw [indicator_of_mem (show ω ∈ E from h)]
      simp [matchSize,h,binProb,c]
    · rw [indicator_of_notMem (show ω ∉ E from h)]
      simp [matchSize,h]
  simp_rw [he]
  rw [integral_indicator₀ hm,setIntegral_const,smul_eq_mul,← Arc.split_mass]
  unfold E c
  rw [H.marks_poisson hb hd]
  rfl

theorem Process.split_observed
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : 0 < b) (hd : b < d) (j k : ℕ) :
    Tendsto (fun n => ∫ ω, if (measuredPacket ha (L n) b d (N n) (X n ω)).1 = k+j then
      countMass ha (SplitExit.walk (X n ω)) (N n) (b*L n) (d*L n) j else 0 ∂μ) atTop
      (𝓝 (Switch.mass (log (d/b)/2) j * Switch.mass (log (d/b)/2) k)) := by
  have h := H.crossing_joint ha hv hl hs hn hp hu hz hm hm' hLaw hX hb hd j (matchSize (k+j))
  rw [H.split_expectation hb hd] at h
  simpa only [matchSize,BoundedContinuousFunction.coe_mk,ContinuousMap.coe_mk,ite_mul,
    one_mul,zero_mul] using h

assert_kernel_only Process.split_observed
end TetraStereo.Engine.RingSaddle.Wiener
