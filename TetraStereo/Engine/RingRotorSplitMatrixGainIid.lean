import TetraStereo.Engine.RingRotorSplitDonskerIid
import TetraStereo.Engine.RingRotorSplitMatrixGainTest

/-! # The iid two-scale error law and the three-eighths noise-halving example -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical Width

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a b d M : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance gainIidMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance gainIidBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem bit_limit {y k : ℝ} (hy : y ∈ Ioo 1 (k^2)) (f : ℝ → ℝ) (s : ℝ) :
    1 + (k^2-1) * Extrema.mark f s ≠ y ∧
    bitAt y (1 + (k^2-1) * Extrema.mark f s) = Extrema.mark f s := by
  rcases Extrema.mark_cases f s with h|h
  · simp [h,bitAt,hy.1.not_gt,hy.1.ne]
  rw [h,mul_one,show 1 + (k^2-1) = k^2 by ring]
  simp [bitAt,hy.2,hy.2.ne']

set_option maxHeartbeats 600000 in
theorem Process.iid_disagreement
    (H : Process ν ℱ B) (ha : 0 ≤ a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, Covers 1 (N n))
    (hb : 0 < b) (hd : b ≤ d) {k y : ℝ} (hk : 0 < k) (hy : y ∈ Ioo 1 (k^2)) :
    Tendsto (fun n => μ.real (splitGain (fun _ ω i => X i ω) L N a k y b d n))
      atTop (𝓝 ((1 - (b/d)^2) / 2)) := by
  let C : Bool → ℝ := fun i => if i then d else b
  let K : Bool → ℝ := fun _ => k
  let f := fun (z : Space b d Bool) => (z.2.2 false).2.2
  let g := fun (z : Space b d Bool) => (z.2.2 true).2.2
  have hc : ∀ i, 0 < C i := by
    intro i
    cases i
    · exact hb
    · exact hb.trans_le hd
  have hh : ∀ i, 0 < K i := fun _ => hk
  have hw := H.iid_response ha A hl hs hn hp hb hd hc hh
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h := decision_limit
    (fun n => bundle_meas ha (hp n) (hs n) hb hd C K A.meas)
    (H.bundle_limit_meas hb hd C K) hw hf hg
    (fun ω => (bit_limit hy (track B ω) b).1)
    (fun ω => (bit_limit hy (track B ω) d).1)
  change Tendsto (fun n => μ.real (splitGain (fun _ ω i => X i ω) L N a k y b d n))
    atTop (𝓝 (ν.real {ω | bitAt y (1 + (k^2-1)*Extrema.mark (track B ω) b) ≠
      bitAt y (1 + (k^2-1)*Extrema.mark (track B ω) d)})) at h
  simp_rw [(bit_limit hy _ _).2] at h
  have he := H.sign_chain.parity b d hb hd univ MeasurableSet.univ
  rw [univ_inter,probReal_univ,one_mul] at he
  have hv : ν.real {ω | Extrema.mark (track B ω) b ≠ Extrema.mark (track B ω) d} =
      (1 - (b/d)^2)/2 := by
    simpa only [Switch.change,Switch.flip,orientation,ne_eq,sub_left_inj,
      mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)] using he
  rwa [hv] at h

theorem Process.iid_halving
    (H : Process ν ℱ B) (ha : 0 ≤ a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, Covers 1 (N n))
    (hb : 0 < b) :
    Tendsto (fun n => μ.real (splitGain (fun _ ω i => X i ω) L N a 2 2 b (2*b) n))
      atTop (𝓝 (3/8)) := by
  have h := H.iid_disagreement ha A hl hs hn hp hb (d := 2*b) (by linarith)
    (by norm_num : (0:ℝ) < 2) (y := 2) (by norm_num)
  rwa [show (1 - (b/(2*b))^2) / 2 = 3/8 from Switch.doubled hb] at h

assert_kernel_only Process.iid_disagreement
assert_kernel_only Process.iid_halving
end TetraStereo.Engine.RingSaddle.Wiener
