import TetraStereo.Engine.RingRotorSplitMatrixScale

/-! # Conditional recovery phase and maximal information for persistent random turns -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : ℕ → Ω → ℝ} {l : ℝ}

open Module.End Real
variable {ρ α σ d ω initial : ℝ}

/-- With the first angle and the first sign fixed, the random multiplier
at index zero determines the sign of the second turn. -/
def phases (d ω initial : ℝ) (R : ℕ → Ω → ℝ) (x : Ω) (n : ℕ) :=
  initial + ∑ j ∈ range n, signedTurn d R (amplitude ω) x j

omit m in
lemma phase_identity (x : Ω) :
    changeAngle (phases d ω initial R x) = signedTurn d R (amplitude ω) x := by
  funext n
  rw [changeAngle,phases,phases,sum_range_succ]
  ring

/-- Either the observable space is exactly a line with a simultaneous
decoder or all launch laws agree on null sets. The largest eigenvalue
has the specified sharp growth. -/
def Transition (S : Model (Fin 2)) (p : ℝ) : Prop :=
  (∀ n, IsGreatest {t : ℝ | HasEigenvalue (S.information n) t} (topInfo S n)) ∧
  Growth S p ∧
  (1 < p → ∀ x y, S.law x ≪ S.law y) ∧
  (p ≤ 1 → ∃ v : Plane, v ≠ 0 ∧ S.visible = Submodule.span ℝ {v} ∧
    ∃ D : Record (Fin 2) → S.visible, Measurable D ∧
      ∀ᵐ z ∂GaussianBound.white (Fin 2 × ℕ), ∀ x, D (S.positions x z) = S.kept x) ∧
  ∃ L : Plane →L[ℝ] ℝ, L ≠ 0 ∧
    ((∃ D : Record (Fin 2) → ℝ, Measurable D ∧ ∀ x, ∀ᵐ q ∂S.law x, D q = L (S.u x)) ↔ p ≤ 1)

lemma transition {S : Model (Fin 2)} {φ : ℕ → ℝ} {p c : ℝ}
    (H : S.Planar ρ α σ (fun n => unit (φ n)))
    (hs : Summable (fun n => |changeAngle φ n|^4))
    (ht : Tendsto (fun n : ℕ => energy ρ (changeAngle φ) n - p*log n) atTop (𝓝 c)) :
    Transition S p := by
  have hp := weight_power ht
  have hk := power_criterion (exp_pos _) hp
  obtain ⟨a,L,_,_,A⟩ := rotating_axis H hs
  have h₀ : L ≠ 0 := fun he => by
    have hh := A.unit
    rw [he] at hh
    exact zero_ne_one hh
  refine ⟨greatest S,info_growth A (exp_pos _) hp,
    fun h => (rotating H hs).1 (hk.mpr h),fun h => ?_,L,h₀,?_⟩
  · obtain ⟨v,_,hv,_,hvis,_,hd⟩ := (rotating H hs).2 (mt hk.mp (not_lt.mpr h))
    exact ⟨v,hv,hvis,hd⟩
  · rw [A.recoverable,hk,not_lt]

/-- The bath can be sampled after the schedule. The event on schedules
is independent of the initial angle and of the chosen realization of the
split with those axes. -/
theorem persistence (H : Signs μ R l) (hp : 0 < ρ) (hr : ρ < 1)
    (ω : ℝ) (hd : |d| = 1) :
    ∀ᵐ x ∂μ, ∀ (initial α σ : ℝ) (S : Model (Fin 2)),
      S.Planar ρ α σ (fun n => unit (phases d ω initial R x n)) →
      Transition S (exponent ρ l ω) := by
  filter_upwards [H.persistence_limit hp hr ω hd] with x hx initial α σ S hS
  obtain ⟨c,hc⟩ := hx
  apply transition (c := c) hS
  · rw [phase_identity]
    simpa only [signedTurn,abs_mul,H.signed hd,mul_one] using amplitude_fourth ω
  · rw [phase_identity]
    exact hc

assert_kernel_only phase_identity
assert_kernel_only transition
assert_kernel_only persistence
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
