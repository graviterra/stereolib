import TetraStereo.Engine.RingRotorSplitMatrixStampKinematic
import TetraStereo.Engine.RingRotorSplitBoostForce

/-! # Accumulating observations of the scalar and molecular equations -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Stamp

variable {ι : Type}

open TetraStereo.Engine.RingSaddle.Missing TetraStereo.Engine.RingSaddle.Boost.Cluster

theorem molecular {I J : Type} {F : Force I J} {x : Phase (I × J)}
    {W : Bath I J} {Z : Orbit I J} (h : Dynamics F x W Z) (hw : W 0 = 0) :
    Kinematic x Z := by
  refine ⟨?_,fun i => (continuous_apply i).comp h.continuous.snd,h.position⟩
  funext i
  simp [h.velocity 0 le_rfl,hw]

def scalar (X : ℝ → Initial) := fun s => state (X s)

theorem free {x : Initial} {w : ℝ → ℝ} {X : ℝ → Initial}
    (h : OU.Solution x w X) (hw : w 0 = 0) :
    Kinematic (state x) (scalar X) := by
  refine ⟨?_,fun _ => h.cont.snd,fun s hs _ => h.position s hs⟩
  funext _
  simp [scalar,state,h.velocity 0 le_rfl,hw]

theorem molecular_launch {I J : Type} {F : Force I J} {x : Phase (I × J)}
    {W : Bath I J} {Z : Orbit I J} (h : Dynamics F x W Z) (hw : W 0 = 0)
    {y : Record (I × J)} (hy : Near 0 y) (hr : Reads Z y) : decoder 0 y = x :=
  (molecular h hw).launch hy hr

theorem free_launch {x : Initial} {w : ℝ → ℝ} {X : ℝ → Initial}
    (h : OU.Solution x w X) (hw : w 0 = 0)
    {y : Record Unit} (hy : Near 0 y) (hr : Reads (scalar X) y) :
    ((decoder 0 y).1 (), (decoder 0 y).2 ()) = x := by
  rw [(free h hw).launch hy hr]
  rfl

assert_kernel_only molecular_launch
assert_kernel_only free_launch
end TetraStereo.Engine.RingSaddle.Split.Stamp
