import TetraStereo.Engine.RingRotorSplitMatrixPivot

/-! # Normalized scalar response of the largest exposure coordinate -/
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


theorem read_error (n : ℕ) (x : Plane) :
    |S.readRow a n x - S.slope a n x| ≤
        (2*(1+α)/α) * (S.decay ρ a n * |wedge a x|) := by
  have ht := H.readBound J.ne n (x - S.slope a n x • a)
  rw [map_sub,map_smul,smul_eq_mul,H.read_self J.ne,mul_one] at ht
  refine ht.trans_eq ?_
  rw [relative,map_sub,map_smul,← residual]
  congr 1
  have hp := H.nonzero n J.ne
  rw [decay]
  field_simp
  nlinarith [H.height J.ne n x]

theorem read_limit (x : Plane) : Tendsto (fun n => S.readRow a n x) atTop (𝓝 (L x)) := by
  obtain ⟨r,hr,hr'⟩ := exists_between H.contract
  obtain ⟨C,_,hc⟩ := H.geometric J.ne J.slow hr
  have hρ := H.positive
  have hd : Summable (S.decay ρ a) := Summable.of_nonneg_of_le
    (fun n => by unfold decay; positivity) hc
    ((summable_geometric_of_lt_one (hρ.trans hr).le hr').mul_left C)
  have hh := (hd.mul_right |wedge a x|).mul_left (2*(1+α)/α)
  have he : Tendsto (fun n => S.readRow a n x - S.slope a n x) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact J.read_error n x)
      hh.tendsto_atTop_zero
  simpa using he.add (J.limit x)

assert_kernel_only read_error
assert_kernel_only read_limit
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
