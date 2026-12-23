import TetraStereo.Engine.RingRotorSplitMatrixHalfLocal

/-! # Real-time interpolation of the rescaled molecular clock -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Width
variable {Ω : Type*}

local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

def drawSpline (v L : ℝ) (x : ℕ → ℝ) : C(ℝ,ℝ) :=
  ⟨fun t => spline x (max t 0 * L^2 / v) / L,
    (spline_joint.comp (f := fun t : ℝ => (x,max t 0 * L^2 / v))
      (by fun_prop)).div_const _⟩

theorem continuous_draw (v L : ℝ) : Continuous (drawSpline v L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (spline_joint.comp (f := fun p : (ℕ → ℝ) × ℝ => (p.1,max p.2 0 * L^2 / v))
    (by fun_prop)).div_const _

def halfWalk (X : ℕ → Ω → ℝ) (v L : ℝ) (ω : Ω) : C(ℝ,ℝ) :=
  drawSpline v L (fun i => X i ω)

theorem halfWalk_meas [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} (hx : ∀ i, Measurable (X i))
    (v L : ℝ) : Measurable (halfWalk X v L) :=
  (continuous_draw v L).measurable.comp (measurable_pi_lambda _ hx)

theorem halfWalk_at (X : ℕ → Ω → ℝ) {v L : ℝ} (_hv : 0 < v) (_hl : 0 < L)
    (ω : Ω) (t : ℝ) {i : ℕ} (hi : max t 0 * L^2 / v ∈ Icc (i:ℝ) (i+1)) :
    halfWalk X v L ω t = (1-(max t 0 * L^2 / v - i))*(walk X i ω/L) +
      (max t 0 * L^2 / v - i)*(walk X (i+1) ω/L) := by
  change spline (fun j => X j ω) _ / L = _
  rw [spline_value _ hi,walk,walk,Finset.sum_range_succ]
  ring

theorem halfWalk_nodes (X : ℕ → Ω → ℝ) {v : ℝ} {L : ℕ → ℝ}
    (hv : 0 < v) (hL : ∀ n, 0 < L n) :
    Response.Interpolates (fun _ ω i => X i ω) (fun n => halfWalk X v (L n)) L v := by
  intro n ω i
  have hl := hL n
  have ht : max ((i:ℝ) * v / L n ^ 2) 0 * L n^2 / v = i := by
    rw [max_eq_left (by positivity)]
    field_simp
  rw [halfWalk_at X hv hl _ _ (i := i) (by rw [ht]; exact ⟨le_rfl,by linarith⟩),ht]
  simp only [sub_self,sub_zero,zero_mul,add_zero,one_mul]
  have he : SplitExit.walk (fun j => X j ω) i = walk X i ω := by
    clear ht
    induction i with
    | zero => rfl
    | succ i ih => rw [SplitExit.walk_step,ih,walk,walk,Finset.sum_range_succ]
  rw [he]

assert_kernel_only halfWalk_meas
assert_kernel_only halfWalk_at
assert_kernel_only halfWalk_nodes
end TetraStereo.Engine.RingSaddle.Width
