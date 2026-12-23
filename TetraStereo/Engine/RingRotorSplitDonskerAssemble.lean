import Mathlib.Algebra.Order.Floor.Semifield
import TetraStereo.Engine.RingRotorSplitDonskerRare
import TetraStereo.Engine.RingRotorSplitMatrixCentralBlocks

/-! # A continuous way to reconstruct coarse paths from standard increments -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

def assemble (m : ℕ) (d : ℝ) (u : Fin m → ℝ) (j : ℕ) :=
  d * ∑ i ∈ Finset.range j, if h : i < m then u ⟨i,h⟩ else 0

theorem assemble_sum {m j : ℕ} (hj : j ≤ m) (d : ℝ) (u : Fin m → ℝ)
    (f : ℕ → ℝ) (hu : ∀ i : Fin m, u i = f (i.val+1) - f i.val) :
    assemble m d u j = d*(f j - f 0) := by
  rw [assemble,← Finset.sum_range_sub]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dif_pos ((Finset.mem_range.mp hi).trans_le hj),hu]

theorem continuous_assemble (m : ℕ) :
    Continuous (fun p : ℝ × (Fin m → ℝ) => polygon m (assemble m p.1 p.2)) := by
  refine (continuous_polygon m).comp (continuous_pi fun j => ?_)
  unfold assemble
  refine continuous_fst.mul (continuous_finset_sum _ fun i _ => ?_)
  by_cases hi : i < m
  · simp only [dif_pos hi]
    exact (continuous_apply _).comp continuous_snd
  simp only [dif_neg hi]
  exact continuous_const

theorem polygon_agree {m : ℕ} (hm : 0 < m) (f g : ℕ → ℝ)
    (he : ∀ j ≤ m, f j = g j) : polygon m f = polygon m g := by
  ext t
  obtain ⟨j,hj,ha⟩ := polygon_index hm t
  rw [polygon_eval hm f t hj ha, polygon_eval hm g t hj ha,he j hj.le,he (j+1) hj]

def factor (m n : ℕ) (v : ℝ) := √((↑(n/m:ℕ):ℝ)*v)/√(n*v)

omit [MeasurableSpace Ω] in
theorem coarse_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n/m) (hv : 0 < v) (ω : Ω) :
    coarse X v m n ω = polygon m (assemble m (factor m n v) (blocks X v m (n/m) ω)) := by
  refine polygon_agree hm _ _ fun j hj => ?_
  rw [assemble_sum hj _ _ (fun i => walk X (i*(n/m)) ω / √((↑(n/m:ℕ):ℝ)*v))
    (by intro i; rw [blocks,sub_div])]
  have hw : walk X 0 ω = 0 := by simp [walk]
  rw [zero_mul,hw,zero_div,sub_zero,factor,ordinate]
  field_simp

theorem factor_limit {m : ℕ} (hm : 0 < m) (hv : 0 < v) :
    Tendsto (fun n => factor m n v) atTop (𝓝 ((√(m:ℝ))⁻¹)) := by
  have h := ((tendsto_nat_floor_mul_div_atTop
    (show (0:ℝ) ≤ (m:ℝ)⁻¹ by positivity)).comp tendsto_natCast_atTop_atTop).sqrt
  rw [sqrt_inv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,inv_mul_eq_div,Nat.floor_div_natCast,Nat.floor_natCast,
    factor, ← sqrt_div (show (0:ℝ) ≤ (↑(n/m:ℕ):ℝ)*v by positivity)]
  congr 1
  field_simp

assert_kernel_only coarse_eq
assert_kernel_only continuous_assemble
assert_kernel_only factor_limit
end TetraStereo.Engine.RingSaddle.Width
