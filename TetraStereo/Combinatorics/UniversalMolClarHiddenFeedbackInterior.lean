import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackCut

/-! # A stochastic interpolation with unnormalized column totals -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {r : Bool} {x y : ℝ}

namespace Feedback

theorem interior {X Y U V : ℝ} (lo : X ≤ 3/5*Y) (hi : peak r*V ≤ U)
    (s : X+U = x) (t : Y+V = y) (lp : 3/5*y < x) (up : x < peak r*y)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hv : 0 ≤ V) :
    ∃ f g : Bool → ℝ, Distribution f ∧ Distribution g ∧
      ∀ b c, cut r x y b c = (if b then Y else X) * f c + (if b then V else U) * g c := by
  have y0 : 0 < Y := by
    by_contra! l
    have e := le_antisymm l hy
    rw [e,zero_add] at t
    rw [e] at lo
    rw [t] at hi
    linarith
  have dx : 3/5*V < U := by linarith
  have det : 0 < U*Y-X*V := by
    nlinarith only [mul_lt_mul_of_pos_right dx y0,mul_le_mul_of_nonneg_right lo hv]
  let A := cut r x y false
  let B := cut r x y true
  have a : ∑ c, A c = x := cut_total r false x y
  have d : ∑ c, B c = y := cut_total r true x y
  have h (c : Bool) : 0 ≤ B c := cut_nonneg _ _ _ (by linarith) (by linarith)
  have line (c : Bool) : A c = ratioAt r c * B c := by
    have e : ¬(x ≤ 3/5*y ∨ peak r*y ≤ x) := by push_neg; exact ⟨lp,up⟩
    simp [A,B,cut,e]
  refine ⟨fun c => (B c*U-A c*V)/(U*Y-X*V),fun c => (A c*Y-B c*X)/(U*Y-X*V),
    ⟨fun c => div_nonneg ?_ det.le,?_⟩,⟨fun c => div_nonneg ?_ det.le,?_⟩,?_⟩
  · rw [line]
    have e : ratioAt r c * V ≤ U := by
      cases c
      · exact dx.le
      exact hi
    nlinarith only [mul_le_mul_of_nonneg_left e (h c)]
  · rw [←sum_div,sum_sub_distrib,←sum_mul,←sum_mul,a,d,←s,←t,div_eq_iff det.ne']
    ring
  · rw [line]
    have e : X ≤ ratioAt r c * Y := by
      cases c
      · exact lo
      change X ≤ peak r * Y
      nlinarith only [lo,y0,peak_gt r]
    nlinarith only [mul_le_mul_of_nonneg_left e (h c)]
  · rw [←sum_div,sum_sub_distrib,←sum_mul,←sum_mul,a,d,←s,←t,div_eq_iff det.ne']
    ring
  intro b c
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false] <;>
    unfold A B <;> rw [←mul_div_assoc,←mul_div_assoc,←add_div,eq_div_iff det.ne'] <;> ring

assert_kernel_only interior

end Feedback

end
end TetraStereo.Clar.Hidden
