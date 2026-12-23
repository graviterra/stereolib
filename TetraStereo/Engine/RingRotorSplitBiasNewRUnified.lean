import TetraStereo.Engine.RingRotorSplitBiasNewRStrata

/-! # The entire list law of the measured roots and translated fitted velocities -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical Width
open Vary.Anchor
variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a b d M v : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {r : ℕ → ℝ} {q C : ℝ}

local instance velocityFamilyRUnifiedMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance velocityFamilyRUnifiedBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

def fitFamily (ha : 0 < a) {T : Option ℕ} (hp : covers 1 T)
    (b d x u : ℝ) (φ : ∀ k, Vary.Anchor.Test k) (s : ℕ → ℝ) (p : Packet) :=
  ∫ w, φ p.1 (p,displayed (dividersOf p.1 b d p) x (atScale p.1 x p)
    (fittedError ha s hp u w)) ∂source T

theorem fitFamily_eq (ha : 0 < a) {T : Option ℕ} (hp : covers 1 T)
    (b d x u : ℝ) (φ : ∀ k, Vary.Anchor.Test k) (s : ℕ → ℝ) (p : Packet) :
    fitFamily ha hp b d x u φ s p = familyProbe ha hp b d x φ s p := by
  rw [fitFamily,familyProbe,← fitValue_eq (u := u),fitValue,if_pos rfl]

theorem Process.iid_marked_tagged
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, covers 1 (N n))
    (hb : 0 < b) (hd : b < d) (u : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 q))
    (φ : ∀ k, Tagged k) (hφ : ∀ k, ‖φ k‖ ≤ C) :
    Tendsto (fun n => ∫ ω, fitFamily ha (hp n) b d (L n) (u n) (fun i => sliceTest (φ i) (r n))
      (SplitExit.walk (fun i => X i ω)) (measuredPacket ha (L n) b d (N n) (fun i => X i ω)) ∂μ)
      atTop (𝓝 (∫ ω, familyLimit (fun i => sliceTest (φ i) q) (marks (track B ω) b d) ∂ν)) := by
  simp_rw [fitFamily_eq]
  exact H.marked_tagged ha A.positive hl hs hn hp
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) (fun _ => A.meas) hb hd hr φ hφ

/-- The joint law on the countable disjoint union. Each test can depend on the
observed count, with no finite cutoff, if the family is uniformly bounded. -/
theorem Process.iid_marked_family
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, covers 1 (N n))
    (hb : 0 < b) (hd : b < d) (u : ℕ → ℝ)
    (φ : ∀ k, Vary.Anchor.Test k) (hφ : ∀ k, ‖φ k‖ ≤ C) :
    Tendsto (fun n => ∫ ω, fitFamily ha (hp n) b d (L n) (u n) φ
      (SplitExit.walk (fun i => X i ω)) (measuredPacket ha (L n) b d (N n) (fun i => X i ω)) ∂μ)
      atTop (𝓝 (∫ ω, familyLimit φ (marks (track B ω) b d) ∂ν)) := by
  let ψ (k : ℕ) : Tagged k := (φ k).compContinuous ⟨Prod.snd,continuous_snd⟩
  have hψ (k : ℕ) : ‖ψ k‖ ≤ C := ((φ k).norm_compContinuous_le _).trans (hφ k)
  have he (t : ℝ) : (fun k => sliceTest (ψ k) t) = φ := by
    funext k
    exact DFunLike.ext _ _ fun _ => rfl
  have h := H.iid_marked_tagged ha A hl hs hn hp hb hd u
    (tendsto_const_nhds (x := (0:ℝ))) ψ hψ
  simp only [he] at h
  exact h

assert_kernel_only fitFamily_eq
assert_kernel_only Process.iid_marked_tagged
assert_kernel_only Process.iid_marked_family
end TetraStereo.Engine.RingSaddle.Wiener
