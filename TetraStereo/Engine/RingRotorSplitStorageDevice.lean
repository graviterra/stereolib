import TetraStereo.Engine.RingRotorSplitStorageLattice

/-! # A mixed protocol using exact positions, Cartesian rounding and uniform errors -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} [Fintype ι] {S : Schedule ι}

/-- The frame indices start at zero, so radius n is δ_{n+1}/2. Each
uniform error is twice this radius times an independent unit-interval draw. -/
structure Device (ι : Type*) where
  radius : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ radius n
  grid : ℕ → Bool
  origin : Record ι

namespace Device

def unitLaw : Measure ℝ := volume.restrict (Ioo (-(1/2)) (1/2))

instance unitLaw_prob : IsProbabilityMeasure unitLaw := by
  constructor
  rw [unitLaw,Measure.restrict_apply_univ,Real.volume_Ioo]
  norm_num

def draws (ι : Type*) : Measure (Kicks ι) :=
  Measure.infinitePi (fun _ : ι × ℕ => unitLaw)

instance draws_prob (ι : Type*) : IsProbabilityMeasure (draws ι) := by
  unfold draws
  infer_instance

lemma interior_draws : ∀ᵐ z ∂draws ι, ∀ n i, z (i,n) ∈ Ioo (-(1/2):ℝ) (1/2) := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ι × ℕ => unitLaw)
    (i,n)).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)

variable (D : Device ι)

def reading (n : ℕ) (i : ι) (q z : ℝ) :=
  if D.radius n = 0 then q else
  if D.grid n then nearest (D.origin n i) (D.radius n) q else q + 2*D.radius n*z

def sensor : Sensor ι (Kicks ι) where
  report x n i := D.reading n i (x.1 n i) (x.2 (i,n))
  meas := by
    refine measurable_pi_lambda _ fun n => measurable_pi_lambda _ fun i => ?_
    unfold reading
    split
    · fun_prop
    split
    · exact (nearest_meas _ _).comp (by fun_prop)
    · fun_prop

omit [Fintype ι] in
theorem causal : D.sensor.Causal := by
  intro q p z m h n hn
  simp only [sensor,h n hn]

def valid (n : ℕ) (r : ι → ℝ) :=
  D.grid n = true → ∀ i, ∃ k : ℤ, r i = lattice (D.origin n i) (D.radius n) k

open Classical in
def cell (n : ℕ) (r : ι → ℝ) : Set (ι → ℝ) :=
  if D.radius n = 0 then {r} else if D.valid n r then Metric.ball r (D.radius n) else ∅

def cells (h : ∀ n, IsOpenMap (frame S n)) : Cells S where
  Q := D.cell
  regular := by
    intro n r
    unfold cell
    split
    · exact Or.inr (subsingleton_singleton)
    split
    · exact Or.inl Metric.isOpen_ball
    · exact Or.inl isOpen_empty
  openFrame := h

theorem within {n : ℕ} {q r : ι → ℝ} (h : q ∈ D.cell n r) :
    ‖q-r‖ ≤ D.radius n := by
  unfold cell at h
  split at h
  · rw [mem_singleton_iff] at h
    rw [h,sub_self,norm_zero]
    exact D.nonneg n
  split at h
  · rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp h).le
  · exact False.elim h

assert_kernel_only interior_draws
assert_kernel_only causal
assert_kernel_only within
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
