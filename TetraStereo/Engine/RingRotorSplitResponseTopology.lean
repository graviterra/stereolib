import TetraStereo.Engine.RingRotorSplitResponseJoint
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The sequential criterion for the joint response law

Closed events may inspect the height uniformly and the slope in L¹ on
any compact positive interval. They may also inspect slopes and gains
pointwise at any prescribed countable set of positive levels.
-/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Response
open Clock Extrema

variable {ι Ω : Type*} {a v : ℝ} {f : ℝ → ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {C K : ι → ℝ}

structure Observation (ι : Type*) where
  curve : ℝ → ℝ
  derivative : ℝ → ℝ
  ratio : ι → ℝ

def observation (C K : ι → ℝ) (a L : ℝ) (N : Option ℕ) (x : ℕ → ℝ) : Observation ι :=
  ⟨fun c => log (SplitExit.record a (c*L) x N) / 2 / L,
    fun c => SplitExit.marginal a (c*L) x N,
    fun i => SplitExit.record a (C i * L + log (K i)) x N / SplitExit.record a (C i * L) x N⟩

def limitObs (C K : ι → ℝ) (f : ℝ → ℝ) : Observation ι :=
  ⟨Extrema.high f,mark f,fun i => 1 + ((K i)^2-1) * mark f (C i)⟩

def Converges (C : ι → ℝ) (Y : ℕ → Observation ι) (Z : Observation ι) : Prop :=
  (∀ b d : ℝ, 0 < b → b ≤ d →
    TendstoUniformlyOn (fun n => (Y n).curve) Z.curve atTop (Icc b d) ∧
    Tendsto (fun n => ∫ c in b..d, |(Y n).derivative c - Z.derivative c|) atTop (𝓝 0) ∧
    (∀ n, IntervalIntegrable (Y n).derivative volume b d) ∧
    IntervalIntegrable Z.derivative volume b d) ∧
  ∀ i, Tendsto (fun n => (Y n).derivative (C i)) atTop (𝓝 (Z.derivative (C i))) ∧
    Tendsto (fun n => (Y n).ratio i) atTop (𝓝 (Z.ratio i))

def ClosedEvent (C : ι → ℝ) (A : Set (Observation ι)) : Prop :=
  ∀ (Y : ℕ → Observation ι) Z, Converges C Y Z → (∀ n, Y n ∈ A) → Z ∈ A

def Interpolates (X : ℕ → Ω → ℕ → ℝ) (U : ℕ → Ω → C(ℝ,ℝ)) (L : ℕ → ℝ) (v : ℝ) :=
  ∀ n ω (i : ℕ), U n ω ((i:ℝ) * v / L n ^ 2) = SplitExit.walk (X n ω) i / L n

theorem on_nodes (hu : Interpolates X U L v) (hv : 0 < v) (hl : Tendsto L atTop atTop)
    (hp : ∀ n, 0 < L n) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {w : ℕ → Ω} {g : C(ℝ,ℝ)} (hg : ∀ t ≥ 0, g t = f t)
    (ht : Tendsto (fun i => U (r i) (w i)) atTop (𝓝 g)) :
    Tracks f (fun i => SplitExit.walk (X (r i) (w i))) (L ∘ r) v := by
  refine tracks_of_interpolation (u := fun i => U (r i) (w i)) hv (hl.comp hr)
    (fun i => hp (r i)) (fun i => hu (r i) (w i)) ?_
  intro T _
  have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht
    (Icc 0 T) isCompact_Icc
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with i hi
  intro t hmem
  rw [← hg t hmem.1]
  exact hi t hmem

theorem Tracks.joint {x : ℕ → ℕ → ℝ}
    (h : Tracks f (fun n => SplitExit.walk (x n)) L v)
    (hf : Extrema.Path f) (ha : 0 ≤ a) (hn : Long N L v) (hp : ∀ n, Covers 1 (N n))
    (hc : ∀ i, 0 < C i) (hk : ∀ i, 0 < K i)
    (hd : ∀ i, ∀ δ > 0, ∃ d > C i, hit f d < hit f (C i) + δ) :
    Converges C (fun n => observation C K a (L n) (N n) (x n)) (limitObs C K f) := by
  constructor
  · intro b d hb hbd
    simp only [observation,limitObs,← as_record,fun n s => marginal_eq (x := x n) (s := s) ha (hp n)]
    have hh := h.curves hf ha hn hp hb hbd
    refine ⟨hh.1,hh.2,fun n => ?_,mark_int hf b d⟩
    exact (unitSlope_height (read_shape a (SplitExit.walk (x n)) (N n))
      (fun _ ht => positive ha (h.start n) (hp n) ht) (h.scale n)).integrable b d
  · intro i
    obtain ⟨p,q,hw⟩ := window_exists hf (hc i) (hd i)
    have hz := h.fixed hf ha (hc i) hn hw
    exact ⟨hz.1,hz.2 _ (hk i)⟩

assert_kernel_only on_nodes
assert_kernel_only Tracks.joint
end TetraStereo.Engine.RingSaddle.Response
