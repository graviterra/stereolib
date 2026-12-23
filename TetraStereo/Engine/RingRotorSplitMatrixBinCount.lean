import TetraStereo.Engine.RingRotorSplitMatrixBinPath

/-! # Conditional count probabilities for any finite family of scaled intervals -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral
open Launch (Bath)
open TetraStereo.Engine.RingSaddle.Profile (energy)
open TetraStereo.Engine.RingSaddle.Profile.Block (tail covers tail_eval)
variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι]

variable {a : ℝ} (ha : 0 < a) {S : Ω → ℕ → ℝ} {N : Option ℕ} (hn : covers 1 N)
    (hm : ∀ i, Measurable (fun ω => S ω i))

local instance binCountSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance binCountBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {X : Ω → ℕ → ℝ}

theorem cumulative_meas (hx : ∀ i, Measurable fun ω => X ω i) (i : ℕ) :
    Measurable (fun ω => SplitExit.walk (X ω) i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    simp_rw [SplitExit.walk_step]
    exact ih.add (hx i)

include hn in
theorem mass_meas (hx : ∀ i, Measurable fun ω => X ω i) (l r : ℝ) (m : ℕ) :
    Measurable fun ω => (source N).real {w |
      Mesh.roots (fun t => trajectory ha (SplitExit.walk (X ω)) N t w) l r = m} :=
  conditional_test ha hn (cumulative_meas hx)
    (A := {f : C(ℝ,ℝ) | Mesh.roots f l r = m})
    (measurableSet_eq_fun (Mesh.roots_measurable _ _) measurable_const)

include hn in
theorem vector_meas (hx : ∀ i, Measurable fun ω => X ω i) (l r : ι → ℝ) (L : ℝ) (m : ι → ℕ) :
    Measurable fun ω => (source N).real {w | ∀ i,
      Mesh.roots (fun t => trajectory ha (SplitExit.walk (X ω)) N t w) (l i*L) (r i*L) = m i} := by
  refine conditional_test ha hn (cumulative_meas hx)
    (A := {f : C(ℝ,ℝ) | ∀ i, Mesh.roots f (l i*L) (r i*L) = m i}) ?_
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (Mesh.roots_measurable _ _) measurable_const

assert_kernel_only mass_meas
assert_kernel_only vector_meas
end TetraStereo.Engine.RingSaddle.Vary.Anchor
