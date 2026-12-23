import TetraStereo.Engine.RingRotorSplitMarkedLimit
import TetraStereo.Engine.RingRotorSplitResponseIdentity

/-! # The Brownian signed list as an almost sure limit of sampled responses
Sampling on a deterministic grid gives measurability without choosing
measurable separating intervals or measurable local extrema. -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

def rising (f : ℝ → ℝ) (z : ℝ) := decide (Extrema.mark f z = 0)
def turnSetList (f : ℝ → ℝ) (b d : ℝ) : Finset ℝ :=
  if h : (Extrema.turns f b d).Finite then h.toFinset else ∅
def marks (f : ℝ → ℝ) (b d : ℝ) : Packet := limiting (turnSetList f b d) (rising f)

def strictOn (f : ℝ → ℝ) (b d : ℝ) :=
  ∃ A : Finset ℝ, (A : Set ℝ) = Extrema.turns f b d ∧
    (∀ z ∈ A, z ∈ Ioo b d ∧ SignedTurn f z (rising f z)) ∧
    ∀ z ∈ Icc b d, z ∉ A → SteadyAt f z

theorem strictOn.transfer {f : ℝ → ℝ} {S : ℕ → ℕ → ℝ}
    (h : strictOn f b d) (ha : 0 < a) (ht : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) (hd : b ≤ d) :
    (∀ᶠ n in atTop, sound (response ha S N n) (b*L n) (d*L n)) ∧
    Tendsto (fun n => packet (response ha S N n) (L n) b d) atTop (𝓝 (marks f b d)) := by
  obtain ⟨A,he,ha',hq⟩ := h
  have hh : turnSetList f b d = A := by simp [turnSetList,← he]
  rw [marks,hh]
  exact packet_limit ha ht hf hN A (rising f) hd ha' hq

omit [IsProbabilityMeasure ν] in
theorem Process.marks_meas (H : Process ν ℱ B) (hd : b ≤ d)
    (ht : ∀ᵐ ω ∂ν, strictOn (track B ω) b d) :
    AEMeasurable (fun ω => marks (track B ω) b d) ν := by
  let l (n : ℕ) := (n:ℝ)+1
  have hp (n) : 0 < l n := by unfold l; positivity
  let S := fun n (ω : Ω') (i : ℕ) => B (i / rate (l n) 1) ω * l n
  let M := fun n (ω : Ω') => packet (tail one_pos (S n ω) 0 none) (l n) b d
  have hm (n) : AEMeasurable (M n) ν := by
    refine packet_meas one_pos (fun m h => by cases h) (S := S n) ?_ (hp n) hd
    exact fun i => (H.meas (show 0 ≤ (i:ℝ) / rate (l n) 1 by unfold rate; positivity)).mul_const _
  apply aemeasurable_of_tendsto_metrizable_ae atTop hm
  filter_upwards [ht] with ω hw
  have hs : Tracks (track B ω) (fun n => S n ω) l 1 := by
    refine ⟨one_pos,tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop,hp,fun n => by simp [S,H.start],?_⟩
    intro T _ ε he
    exact Eventually.of_forall fun n i _ => by
      simpa [S,track,mul_div_cancel_right₀ _ (hp n).ne'] using he
  exact (hw.transfer one_pos hs (H.continuous ω)
    (N := fun _ => none) (fun _ _ => Eventually.of_forall fun _ => trivial) hd).2

def measuredPacket (ha : 0 < a) (L b d : ℝ) (N : Option ℕ) (x : ℕ → ℝ) :=
  packet (tail ha (SplitExit.walk x) 0 N) L b d

theorem measuredPacket_meas [MeasurableSpace Ω] {μ : Measure Ω} {x : Ω → ℕ → ℝ}
    {u : ℝ} {n : Option ℕ} (ha : 0 < a) (hn : Covers 1 n)
    (hx : ∀ i, Measurable (fun ω => x ω i)) (hu : 0 < u) (hd : b ≤ d) :
    AEMeasurable (fun ω => measuredPacket ha u b d n (x ω)) μ := by
  apply packet_meas ha (by rintro k rfl; exact hn) _ hu hd
  intro i
  induction i with
  | zero => simp [SplitExit.walk,SplitExit.word]
  | succ i ih =>
    simp_rw [SplitExit.walk_step]
    exact ih.add (hx i)

assert_kernel_only Process.marks_meas
assert_kernel_only measuredPacket_meas
end TetraStereo.Engine.RingSaddle.Wiener
