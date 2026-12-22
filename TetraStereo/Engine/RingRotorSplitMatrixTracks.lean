import TetraStereo.Engine.RingRotorSplitMatrixLinear

/-! # Selected channels inherit independence and an exact robust decoder -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Joint
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L)
include J


open MeasureTheory ProbabilityTheory GaussianBound
omit J in
def index (S : Model (Fin 2)) (a : Plane) (n : ℕ) := (S.pivot a n,n+1)

omit J in
lemma index_injective (S : Model (Fin 2)) (a : Plane) : Function.Injective (index S a) := by
  intro m n h
  exact Nat.succ.inj (congrArg Prod.snd h : m+1 = n+1)

omit J in
def extracted (S : Model (Fin 2)) (a : Plane) (n : ℕ) (w : Bath (Fin 2)) := w (index S a n)

variable {p c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
    (hp : p ≤ 1)
include hc ht hp

theorem bounded_read {μ : Measure (Bath (Fin 2))} [IsProbabilityMeasure μ]
    (hm : ∀ j, MemLp (fun w => w j) 2 μ)
    (hi : iIndepFun (fun j (w : Bath (Fin 2)) => w j) μ)
    {C : ℝ} (hv : ∀ j, variance (fun w => w j) μ ≤ C) :
    Robust.Readable μ (extracted S a) (signal S a) := by
  exact Robust.linear (X := extracted S a) (fun n => hm (index S a n)) (hi.precomp (g := index S a) (index_injective S a))
    (fun n => hv (index S a n)) J.nonzero (mt (J.signal_phase hc ht).mp (not_lt.mpr hp))

theorem white_read :
    Robust.Readable (white (Fin 2 × ℕ)) (extracted S a) (signal S a) := by
  let ν := fun _ : Fin 2 × ℕ => gaussianReal 0 1
  refine J.bounded_read hc ht hp (C := 1) (fun j => ?_) ?_ (fun j => ?_)
  · have hm : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
    exact hm.comp_measurePreserving (measurePreserving_eval_infinitePi ν j)
  · exact iIndepFun_infinitePi (P := ν) (X := fun _ (t : ℝ) => t) (fun _ => measurable_id)
  · have he := (measurePreserving_eval_infinitePi ν j).variance_fun_comp
      measurable_id.aemeasurable
    exact le_of_eq (by simpa only [ν, white, id_eq, variance_id_gaussianReal,
      NNReal.coe_one] using he)

assert_kernel_only bounded_read
assert_kernel_only white_read
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
