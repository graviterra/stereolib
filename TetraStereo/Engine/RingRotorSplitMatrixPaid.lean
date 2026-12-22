import TetraStereo.Engine.RingRotorSplitMatrixProcess

/-! # Transfer to the actual density, without any derivative of a convolution -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


lemma middle_nonneg (h x : ℝ) : 0 ≤ P.middle h x := by
  rw [middle,flank,mul_pow,P.sq_root]
  exact sub_nonneg.mpr (mul_le_of_le_one_left (P.shape_nonneg _ _)
    (by simpa using pow_le_pow_left₀ (wing_bounds _).1 (wing_bounds (x/h)).2 2))

lemma flank_meas (h : ℝ) : Measurable (P.flank h) := by
  have hm := P.root_meas 1
  unfold flank wing
  fun_prop

lemma middle_piece {h : ℝ} (hh : 0 < h) : Piece (P.middle h) :=
  ⟨(P.shape_meas _).sub ((P.flank_meas h).pow_const _),(P.reserved hh).1,P.middle_nonneg _⟩

variable [IsProbabilityMeasure P.law]

lemma flank_piece (h : ℝ) : Piece (fun x => P.flank h x ^ 2) := by
  have hm := (P.flank_meas h).pow_const 2
  refine ⟨hm,P.shape_piece.int.mono' hm.aestronglyMeasurable ?_,fun _ => sq_nonneg _⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.mp (P.middle_nonneg h x)

lemma pdf_split (s : ℝ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ x : ℝ, blend s (fun y => P.flank h y ^ 2) (gaussianPDFReal 0 1) x +
      blend s (P.middle h) (gaussianPDFReal 0 1) x = P.pdf s x := by
  filter_upwards [(P.flank_piece h).slices normal_piece s,
    (P.middle_piece hh).slices normal_piece s] with x hx hy
  unfold pdf blend
  rw [← integral_add hx hy]
  apply integral_congr_ae
  filter_upwards with z
  unfold middle
  ring

theorem pays (s t : ℝ) : Pays (P.pdf s) t (P.risk s t) := by
  have hn : (∫ x, gaussianPDFReal 0 1 x) = 1 :=
    integral_gaussianPDFReal_eq_one _ one_ne_zero
  rw [risk]
  split_ifs with hs
  · have hi : Integrable (gap (P.root 1) t) :=
      (P.bare (show 0 < |t|+1 by positivity) (le_add_of_nonneg_right zero_le_one)).1
    have hh := Pays.left s P.shape_piece normal_piece (P.sq_root 1)
      (show Piece (gap (P.root 1) t) from
        ⟨gap_meas (P.root_meas 1) _,hi,fun _ => sq_nonneg _⟩)
    rwa [hn,mul_one] at hh
  have hs' := (abs_nonneg t).trans_lt (lt_of_not_ge hs)
  have hh : 0 < s+|t| := by positivity
  have h₁ := Pays.left s (P.flank_piece (s+|t|)) normal_piece
    (F:=P.flank (s+|t|)) (fun _ => rfl) (t:=t)
    ⟨gap_meas (P.flank_meas _) _,(P.marked hh (le_add_of_nonneg_left hs'.le)).1,
      fun _ => sq_nonneg _⟩
  rw [hn,mul_one] at h₁
  have h₂ := Pays.right (t:=t) hs' (P.middle_piece hh) normal_piece
    (G:=bell) (fun z => sq_sqrt (normal_piece.pos z))
    ⟨gap_meas normal_piece.meas.sqrt _,(normal_gap _).1,fun _ => sq_nonneg _⟩
  exact h₁.add h₂ (P.pdf_split s hh)

def upperConstant := (P.fee + 4*(P.tariff * P.toll))/2

theorem hellinger_upper (s t : ℝ) (hs : 0 ≤ s) :
    P.hellinger s t ≤ P.upperConstant * Power.cost P.κ s t := by
  have h := ((P.pays s t).bound (P.pdf_piece s)).2.trans (P.risk_bound hs t)
  unfold hellinger upperConstant
  linarith only [h]

assert_kernel_only pays
assert_kernel_only hellinger_upper
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
