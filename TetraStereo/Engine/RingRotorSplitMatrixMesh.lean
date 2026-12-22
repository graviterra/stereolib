import TetraStereo.Engine.RingRotorSplitMatrixCorrection

/-! # The power-weighted width criterion agrees with the restart width -/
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


open Real
variable {p c : ℝ} (hc : 0 < c)
  (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))

omit J in
include ht in
theorem mesh_scale :
    Tendsto (fun j : ℕ => ‖S.P (j+1) a‖ * ((j+1:ℕ):ℝ)^(p/2)) atTop (𝓝 (√c)) := by
  refine ((ht.sqrt).comp (tendsto_add_atTop_nat 1)).congr fun j => ?_
  have hn : 0 ≤ ((j+1:ℕ):ℝ) := Nat.cast_nonneg _
  rw [Function.comp_apply,Real.rpow_neg hn,div_inv_eq_mul,
    ← Real.sqrt_sq (show 0 ≤ ‖S.P (j+1) a‖ * ((j+1:ℕ):ℝ)^(p/2) by positivity),
    mul_pow,← Real.rpow_mul_natCast hn,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

include hc ht in
theorem mesh_iff (m : ℕ → ℝ) :
    Summable (fun j => m j / ‖S.P (j+1) a‖) ↔
    Summable (fun j : ℕ => m j * ((j+1:ℕ):ℝ)^(p/2)) := by
  have hm := mesh_scale ht
  rw [← Nat.cofinite_eq_atTop] at hm
  constructor
  · intro h
    refine (Summable.mul_tendsto_const h.norm hm).congr fun j => ?_
    have hq := H.nonzero (j+1) J.ne
    field_simp
  · intro h
    refine (Summable.mul_tendsto_const h.norm (hm.inv₀ (sqrt_pos.mpr hc).ne')).congr fun j => ?_
    have hq := H.nonzero (j+1) J.ne
    have hp : 0 < ((j+1:ℕ):ℝ)^(p/2) := by positivity
    field_simp

theorem strength_iff (m : ℕ → ℝ) (hm : ∀ j, 0 ≤ m j) :
    Summable (fun j => m j * ‖H.inverseRow L (j+1)‖) ↔
    Summable (fun j => m j / ‖S.P (j+1) a‖) := by
  obtain ⟨C,_,hb,_⟩ := J.uniform
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (hm j) (norm_nonneg _))
      (fun j => ?_) h
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (hb (j+1)).1 (hm j)
  · intro h
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hm j) (norm_nonneg _))
      (fun j => ?_) (h.mul_left C)
    exact (mul_le_mul_of_nonneg_left (hb (j+1)).2 (hm j)).trans_eq (by ring)

assert_kernel_only mesh_iff
assert_kernel_only strength_iff
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
