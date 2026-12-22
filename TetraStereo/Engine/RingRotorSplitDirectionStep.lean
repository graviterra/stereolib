import TetraStereo.Engine.RingRotorSplitDirectionHeavyRow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Minimal

/-! # A single almost-sure observation event for an entire vector family -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Directions

open Power MatrixLaunch.Model.Robust

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {b : ℕ → E →L[ℝ] ℝ} {s : ℕ → ℝ} {κ : ℝ}


def observed (X : ℕ → Ω → ℝ) (b : ℕ → E →L[ℝ] ℝ) (ω : Ω) (v : E) (n : ℕ) :=
  X n ω + b n v

def Residual (μ : Measure Ω) (X : ℕ → Ω → ℝ) (b : ℕ → E →L[ℝ] ℝ) (W : Submodule ℝ E) :=
  ∃ D : (ℕ → ℝ) → E, Measurable D ∧
    ∀ᵐ ω ∂μ, ∀ v, v - D (observed X b ω v) ∈ W

def ScalarTests (μ : Measure Ω) (X : ℕ → Ω → ℝ) (s : ℕ → ℝ) (κ : ℝ) :=
  ∀ j : ℕ → ℕ, StrictMono j → ∀ d : ℕ → ℝ,
    ¬ Summable (fun n => cost κ (s (j n)) (d n)) →
    ∃ i : ℕ → ℕ, StrictMono i ∧ Readable μ (X ∘ j ∘ i) (d ∘ i)

theorem sharpen {W : Submodule ℝ E} (hw : Residual μ X b W)
    (h : ScalarTests μ X s κ) (hs : ∀ n, 0 ≤ s n) (hk : 0 ≤ κ) (hu : κ ≤ 2)
    (v : W) (hd : ¬ Summable (fun n => cost κ (s n) (b n v))) :
    ∃ V : Submodule ℝ E, Residual μ X b V ∧ V < W := by
  classical
  let B := fun n => (b n).comp W.subtypeL
  obtain ⟨a,ha,j,hj,H,ht⟩ := direction hs hk hu B v hd
  obtain ⟨i,hi,T,hT,hread⟩ := h j hj (fun n => ‖B (j n)‖) H
  obtain ⟨w,hw'⟩ : ∃ w, a w ≠ 0 := by
    by_contra! he
    exact ha (ContinuousLinearMap.ext he)
  let z := (a w)⁻¹ • w
  have hz : a z = 1 := by simp [z,hw']
  let V := (LinearMap.ker a.toLinearMap).map W.subtype
  have hV : V < W := by
    constructor
    · rintro _ ⟨y,_,rfl⟩
      exact y.property
    · intro he
      obtain ⟨y,hy,hzy⟩ := he z.property
      have heq : y = z := Subtype.ext hzy
      change a y = 0 at hy
      exact zero_ne_one (hy.symm.trans (heq ▸ hz : a y = 1))
  obtain ⟨D,hD,hE⟩ := hw
  let Y := fun (y : ℕ → ℝ) n => y (j (i n)) - b (j (i n)) (D y)
  have hY : Measurable Y := measurable_pi_lambda _ fun n =>
    (measurable_pi_apply _).sub ((b _).continuous.measurable.comp hD)
  refine ⟨V,⟨fun y => D y + T (Y y) • (z:E), hD.add ((hT.comp hY).smul measurable_const),?_⟩,hV⟩
  filter_upwards [hE,hread] with ω hω ht' x
  let y := observed X b ω x
  let u : W := ⟨x - D y,hω x⟩
  have he : T (Y y) = a u := by
    apply ht'
    refine ((ht u).comp hi.tendsto_atTop).congr (fun n => ?_)
    change b (j (i n)) (x - D y) / ‖B (j (i n))‖ =
        (X (j (i n)) ω + b (j (i n)) x - b (j (i n)) (D y) - X (j (i n)) ω) / ‖B (j (i n))‖
    rw [map_sub]
    ring
  change x - (D y + T (Y y) • (z:E)) ∈ V
  rw [he]
  refine ⟨u - a u • z,?_,?_⟩
  · change a (u - a u • z) = 0
    simp [hz]
  · change x - D y - a u • (z:E) = _
    abel

assert_kernel_only sharpen
end TetraStereo.Engine.RingSaddle.Directions
