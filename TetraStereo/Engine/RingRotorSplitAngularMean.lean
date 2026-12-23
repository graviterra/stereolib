import TetraStereo.Engine.RingRotorSplitAngularGlobal
import TetraStereo.Engine.RingRotorSplitMarkedSimple

/-! # Conditional mean crossings in a spectral experiment of varying rank -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

open Launch.FiniteShift Spectral

theorem angular_mean {ι : Type} [Fintype ι] (E : Experiment ι)
    {K : Inverse.Curve} (hi : ∀ x, E.info x = K (exp (-2*x))) (hd : b < d) :
    (∫⁻ w, E.zeroCount b d w ∂standard (ι ⊕ ι)) =
      ENNReal.ofReal (∫ x in b..d, angular K x) := by
  have he : E.pace = angular K := by
    funext x
    have hh := (E.log_info_deriv x).deriv
    simp_rw [hi] at hh
    change Profile.slope K x = E.response x at hh
    rw [angular,hh,Experiment.pace]
  rw [E.rice hd,he]

theorem strictOn.angular_limit {f : ℝ → ℝ} {S : ℕ → ℕ → ℝ}
    (h : strictOn f b d) (ha : 0 < a) (ht : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) (hd : b ≤ d) :
    lengthLimit (response ha S N) L b d (marks f b d).1 := by
  obtain ⟨A,he,ha',hq⟩ := h
  have hh : turnSetList f b d = A := by simp [turnSetList,← he]
  rw [marks,hh]
  exact angular_global ha ht hf hN A hd (fun z hz =>
    ⟨(ha' z hz).1,rising f z,(ha' z hz).2⟩) hq

/-- Conditional on a tracking clock, the expected total number of zeros
in the full window tends to one half of the realized Brownian count. -/
theorem Process.conditional_crossings (H : Process ν ℱ B) (hb : 0 < b) (hd : b < d) :
    ∀ᵐ ω ∂ν, ∀ {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ} {a v : ℝ}
      (ha : 0 < a), Tracks (track B ω) S L v → Long N L v →
      ∀ {ι : ℕ → Type} [∀ n, Fintype (ι n)] (E : (n : ℕ) → Experiment (ι n)),
      (∀ n x, (E n).info x = response ha S N n (exp (-2*x))) →
      Tendsto (fun n => ∫⁻ w, (E n).zeroCount (b*L n) (d*L n) w ∂standard (ι n ⊕ ι n))
        atTop (𝓝 (ENNReal.ofReal ((turnsSeen B b d ω:ℝ)/2))) := by
  filter_upwards [H.strict_tables hb hd,H.actual] with ω h hh
  intro L S N a v ha ht hN ι inst E hi
  have hm := strictOn.angular_limit h ha ht (H.continuous ω) hN hd.le
  obtain ⟨A,he,_⟩ := h
  have ha' : turnSetList (track B ω) b d = A := by simp [turnSetList,← he]
  rw [marks,ha'] at hm
  rw [hh b d hb hd,← he,Set.ncard_coe_finset]
  exact (ENNReal.tendsto_ofReal hm).congr fun n =>
    (angular_mean (E n) (hi n) (mul_lt_mul_of_pos_right hd (ht.scale n))).symm

assert_kernel_only Process.conditional_crossings
end TetraStereo.Engine.RingSaddle.Wiener
