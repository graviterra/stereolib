import TetraStereo.Engine.RingRotorSplitCaptureTag

/-! # The same Gaussian draw for levels in the same limiting interval -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance levelProbeSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance levelProbeBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor

open Spectral

open Launch (Bath)
variable {ι : Type} [Fintype ι] {t : ι → ℝ}

variable {S : ℕ → ℕ → ℝ} {f : ℝ → ℝ} {M : Option ℕ}
    (ha : 0 < a) (hn : ∀ n, covers 1 (N n))
def levelValue (ha : 0 < a) (hp : covers 1 M) (t : ι → ℝ) (x : ℝ)
    (φ : ProbeTest ι) (s : ℕ → ℝ) (p : Packet) :=
  ∫ w, φ (p,fun i => actualPath ha s hp w (t i*x)) ∂source M

omit [Fintype ι] in
theorem levelValue_bound (hp : covers 1 M) (t : ι → ℝ) (x : ℝ)
    (φ : ProbeTest ι) (s : ℕ → ℝ) (p : Packet) :
    |levelValue ha hp t x φ s p| ≤ ‖φ‖ := by
  unfold levelValue
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ‖φ‖)
    (Eventually.of_forall fun _ => φ.norm_coe_le_norm _)).trans ?_
  simp

theorem tracked_levels (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (ht : ∀ i, t i ∈ Ioo b d)
    (hz : ∀ i, t i ∉ turnSetList f b d) (φ : ProbeTest ι) :
    Tendsto (fun n => levelValue ha (hn n) t (L n) φ (S n)
      (packet (response ha S N n) (L n) b d)) atTop
      (𝓝 (labelValue φ (marks f b d) (labelNumber f b t))) := by
  let Y := fun n (w : Bath) i => (actual ha (S n) (hn n)).Z (t i*L n) w
  have hy (n) : Measurable (Y n) :=
    measurable_pi_lambda _ (fun _ => (actual ha (S n) (hn n)).measurable_Z _)
  refine tagged_integral (N := N) hy (hs.transfer ha h hf hN hd.le).2 ?_ φ
  have hq := fixed_probes ha hn h hf hN hs t (fun i => Ioo_subset_Icc_self (ht i)) hz
  have he : (fun i => (probeIndex (turnSetList f b d) (t i)).val) = labelNumber f b t := by
    ext i
    change _ = (turnSetList f b (t i)).card
    rw [labels_filter hs (ht i).2]
    rfl
  convert hq using 1
  · funext n
    apply Subtype.ext
    exact actual_panel ha (S n) (hn n) _
  · congr 1
    apply Subtype.ext
    change Arc.noiseLaw.map (reuse (labelNumber f b t)) = _
    rw [← he]
    exact (probe_sample (turnSetList f b d) t).symm

assert_kernel_only tracked_levels
end TetraStereo.Engine.RingSaddle.Wiener
