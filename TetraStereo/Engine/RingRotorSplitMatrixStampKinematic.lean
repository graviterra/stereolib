import TetraStereo.Engine.RingRotorSplitMatrixStampDecoder

/-! # No delay and dense observation of a kinetic path

The position equation and continuity of velocity alone suffice. In
particular no force or noise model, or independence of observation
times and dynamics, is required.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Stamp

variable {ι : Type}

structure Kinematic (x : Phase ι) (z : ℝ → Phase ι) : Prop where
  start : (z 0).2 = x.2
  continuous : ∀ i, Continuous (fun t => (z t).2 i)
  position : ∀ t ≥ 0, ∀ i, (z t).1 i = x.1 i + ∫ r in (0:ℝ)..t, (z r).2 i

def Reads (z : ℝ → Phase ι) (y : Record ι) :=
  ∀ n, 0 ≤ (y n).1 → (y n).2 = (z (y n).1).1

variable {t : ℝ} {x : Phase ι} {z : ℝ → Phase ι} {y : Record ι}

theorem Kinematic.phase (h : Kinematic x z) (ht : 0 ≤ t)
    (hy : Near t y) (hr : Reads z y) : decoder t y = z t := by
  let Q := fun t i => x.1 i + ∫ r in (0:ℝ)..t, (z r).2 i
  have hd (i) : HasDerivAt (fun r => Q r i) ((z t).2 i) t :=
    (intervalIntegral.integral_hasDerivAt_right
      ((h.continuous i).intervalIntegrable 0 t)
      (h.continuous i).aestronglyMeasurable.stronglyMeasurableAtFilter
      (h.continuous i).continuousAt).const_add _
  have he (r) (h' : 0 ≤ r) : (z r).1 = Q r := funext (h.position r h')
  rw [hy.exact Q _ hd (fun n hn => (hr n (ht.trans hn.le)).trans (he _ (ht.trans hn.le))),
    ← he t ht]

theorem Kinematic.launch (h : Kinematic x z) (hy : Near 0 y) (hr : Reads z y) :
    decoder 0 y = x := by
  rw [h.phase le_rfl hy hr]
  exact Prod.ext (funext fun i => by simp [h.position 0 le_rfl]) h.start

def delayed (a : ℝ) (y : Record ι) (r : ℝ) := decoder (a + max r 0) y

@[fun_prop] theorem delayed_meas (a : ℝ) : Measurable (delayed (ι := ι) a) :=
  measurable_pi_lambda _ fun _ => decoder_meas _

theorem Kinematic.dense (h : Kinematic x z) (ht : 0 ≤ t)
    (hy : ∀ r ≥ t, Near r y) (hr : Reads z y) :
    delayed t y = fun r => z (t + max r 0) := by
  funext r
  have hu : t ≤ t + max r 0 := le_add_of_nonneg_right (le_max_right _ _)
  exact h.phase (ht.trans hu) (hy _ hu) hr

assert_kernel_only Kinematic.phase
assert_kernel_only Kinematic.launch
assert_kernel_only delayed_meas
assert_kernel_only Kinematic.dense
end TetraStereo.Engine.RingSaddle.Split.Stamp
