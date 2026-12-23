import TetraStereo.Engine.RingRotorSplitExistJointLabels

/-! # One bath feeds all fixed evaluations and all translated curves -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {ι : Type} [Fintype ι] {t : ι → ℝ}

open TopologicalSpace
local instance posMeasJntRecord : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelJntRecord : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩


def jointRow {M : Option ℕ} (ha : 0 < α) (hp : covers 1 M) (s : ℕ → ℝ)
    (a : Fin (k+1) → ℝ) (x : ℝ) (r : Fin k → ℝ) (t : ι → ℝ) (p : Packet) (w : Bath) :
    JointOutput ι k :=
  (p, displayed a x r (actualPath ha s hp w),fun i => actualPath ha s hp w (t i*x))

omit [Fintype ι] in
theorem jointRow_meas {M : Option ℕ} (hp : covers 1 M) (s : ℕ → ℝ) (a : Fin (k+1) → ℝ)
    (x : ℝ) (r : Fin k → ℝ) (t : ι → ℝ) (p : Packet) :
    Measurable (jointRow ha hp s a x r t p) :=
  measurable_const.prodMk (((displayed_meas ..).comp (actualPath_meas ha s hp)).prodMk
    (measurable_pi_lambda _ fun _ => (actual ha s hp).measurable_Z _))

def jointInput (ha : 0 < α) (M : Option ℕ) (s : ℕ → ℝ)
    (a : Fin (k+1) → ℝ) (x : ℝ) (t : ι → ℝ) (w : Bath) (i : Fin (k+1) ⊕ ι) :=
  trajectory ha s M (Sum.elim a t i*x) w

omit [Fintype ι] in
theorem jointInput_meas {M : Option ℕ} (hp : covers 1 M) (s : ℕ → ℝ) (a : Fin (k+1) → ℝ)
    (x : ℝ) (t : ι → ℝ) : Measurable (jointInput ha M s a x t) :=
  measurable_pi_lambda _ fun _ => (actual ha s hp).measurable_Z _

assert_kernel_only jointRow_meas
end TetraStereo.Engine.RingSaddle.Vary.Anchor
