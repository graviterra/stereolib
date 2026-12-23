import TetraStereo.Engine.RingRotorSplitCaptureLaw
import TetraStereo.Engine.RingRotorSplitArcThin

/-! # From conditional counts to the law of the observed crossings jointly with the marked clock -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance countTestSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance countTestBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor

open Spectral
def unitCut : BoundedContinuousFunction ℝ ℝ :=
  ⟨⟨fun x => min |x| 1, by fun_prop⟩, by
    refine ⟨1, fun x y => ?_⟩
    rw [Real.dist_eq]
    change |min |x| (1:ℝ) - min |y| (1:ℝ)| ≤ 1
    exact abs_le.mpr ⟨by linarith [min_le_right |y| (1:ℝ),show 0 ≤ min |x| (1:ℝ) by positivity],
      by linarith [min_le_right |x| (1:ℝ),show 0 ≤ min |y| (1:ℝ) by positivity]⟩⟩

def countTest (g : BoundedContinuousFunction Packet ℝ) :
    BoundedContinuousFunction (Packet × ℝ) ℝ :=
  g.compContinuous ⟨Prod.fst,continuous_fst⟩ * unitCut.compContinuous ⟨Prod.snd,continuous_snd⟩

omit [IsProbabilityMeasure μ] in
theorem countTest_eval (g : BoundedContinuousFunction Packet ℝ)
    {Q : ProbabilityMeasure (Packet × ℝ)} {p : Ω → Packet} {c : Ω → ℝ}
    (h : (Q : Measure _) = μ.map (fun ω => (p ω,c ω))) (hc : ∀ ω, c ω ∈ Icc (0:ℝ) 1) :
    (∫ z, countTest g z ∂(Q : Measure _)) = ∫ ω, g (p ω) * c ω ∂μ := by
  have hz : μ.map (fun ω => (p ω,c ω)) ≠ 0 := by rw [← h]; exact NeZero.ne _
  rw [h,integral_map (AEMeasurable.of_map_ne_zero hz)
    (countTest g).continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  change g (p ω) * min |c ω| 1 = _
  rw [abs_of_nonneg (hc ω).1,min_eq_left (hc ω).2]

theorem Process.crossing_joint
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : 0 < b) (hd : b < d) (j : ℕ) (g : BoundedContinuousFunction Packet ℝ) :
    Tendsto (fun n => ∫ ω, g (measuredPacket ha (L n) b d (N n) (X n ω)) *
      countMass ha (SplitExit.walk (X n ω)) (N n) (b*L n) (d*L n) j ∂μ) atTop
      (𝓝 (∫ ω, g (marks (track B ω) b d) * binProb j (marks (track B ω) b d) ∂ν)) := by
  obtain ⟨Q,hQ,R,hR,hr⟩ := H.crossing_mass_law ha hv hl hs hn hp hu hz hm hm' hLaw hX hb hd j
  have he := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hr (countTest g)
  have hi (p : Packet) : binProb j p ∈ Icc (0:ℝ) 1 := by
    unfold binProb
    rw [← Arc.count_prob]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  simp_rw [countTest_eval g (hR _) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩),
    countTest_eval g hQ (fun _ => hi _)] at he
  exact he

assert_kernel_only Process.crossing_joint
end TetraStereo.Engine.RingSaddle.Wiener
