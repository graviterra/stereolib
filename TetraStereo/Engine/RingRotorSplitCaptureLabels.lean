import TetraStereo.Engine.RingRotorSplitCaptureExhaustive

/-! # Recording a finite set of levels by the number of preceding turns -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance fixedMarkSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance fixedMarkBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor

open Spectral

open Launch (Bath)
variable {ι : Type} [Fintype ι] {t : ι → ℝ}

abbrev ProbeTest (ι : Type) := BoundedContinuousFunction (Packet × (ι → ℝ)) ℝ

def labelNumber (f : ℝ → ℝ) (b : ℝ) (t : ι → ℝ) (i : ι) := (marks f b (t i)).1

theorem Process.labelNumber_meas (H : Process ν ℱ B) (hb : 0 < b) (ht : ∀ i, b < t i) :
    AEMeasurable (fun ω => labelNumber (track B ω) b t) ν :=
  aemeasurable_pi_lambda _ fun i =>
    (H.marks_meas (ht i).le (H.strict_tables hb (ht i))).fst

theorem labels_filter {f : ℝ → ℝ} (hs : strictOn f b d)
    {x : ℝ} (hx : x < d) :
    turnSetList f b x = (turnSetList f b d).filter (· < x) := by
  have hf : (Extrema.turns f b d).Finite := by
    obtain ⟨A,he,_⟩ := hs
    rw [← he]
    exact A.finite_toSet
  have hf' : (Extrema.turns f b x).Finite :=
    hf.subset fun _ hh => ⟨⟨hh.1.1,hh.1.2.trans hx⟩,hh.2⟩
  ext z
  simp only [turnSetList,dif_pos hf,dif_pos hf',Finset.mem_filter,Finite.mem_toFinset]
  simp only [Extrema.turns,mem_setOf_eq,mem_Ico]
  grind

def labelValue (φ : ProbeTest ι) (p : Packet) (j : ι → ℕ) :=
  ∫ w, φ (p,fun i => w (j i)) ∂Arc.noiseLaw

theorem labelValue_meas (φ : ProbeTest ι) :
    Measurable (fun y : Packet × (ι → ℕ) => labelValue φ y.1 y.2) := by
  refine measurable_from_prod_countable_left fun j => ?_
  have hm : Measurable (fun z : Packet × (ℕ → ℝ) => φ (z.1,fun i => z.2 (j i))) :=
    φ.continuous.measurable.comp (measurable_fst.prodMk
      (measurable_pi_lambda _ fun i => (measurable_pi_apply (j i)).comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [Fintype ι] in
theorem labelValue_bound (φ : ProbeTest ι) (p : Packet) (j : ι → ℕ) :
    |labelValue φ p j| ≤ ‖φ‖ := by
  unfold labelValue
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ‖φ‖)
    (Eventually.of_forall fun _ => φ.norm_coe_le_norm _)).trans ?_
  simp

assert_kernel_only Process.labelNumber_meas
assert_kernel_only labelValue_meas
end TetraStereo.Engine.RingSaddle.Wiener
