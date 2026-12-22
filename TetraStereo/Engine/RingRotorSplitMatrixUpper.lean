import TetraStereo.Engine.RingRotorSplitMatrixPaid

/-! # Uniform Hellinger bound for arbitrary translated smoothed cusp densities -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


open Affinity Power
variable [IsProbabilityMeasure P.law]

theorem pdf_total (s : ℝ) : (∫ x, P.pdf s x) = 1 := by
  haveI : IsProbabilityMeasure (P.noise s) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  simpa using (P.average s univ MeasurableSet.univ).symm

theorem overlap_eq (s t : ℝ) :
    1 - overlap volume (P.pdf s) (fun x => P.pdf s (x+t)) = P.hellinger s t := by
  let F := P.pdf s
  let G := fun x => √(F x)
  have hp : Piece F := P.pdf_piece _
  have he (x : ℝ) : √(F x * F (x+t)) =
      (F x + F (x+t) - gap G t x)/2 := by
    rw [sqrt_mul (hp.pos _),gap,sub_sq]
    unfold G
    rw [sq_sqrt (hp.pos _),sq_sqrt (hp.pos _)]
    ring
  have hi : Integrable (fun x => F x + F (x+t)) := hp.int.add (hp.int.comp_add_right _)
  have hj : Integrable (gap G t) := ((P.pays s t).bound hp).1
  have hn : (∫ x, F x) = 1 := P.pdf_total s
  change 1 - (∫ x, √(F x * F (x+t))) = (∫ x, gap G t x)/2
  simp_rw [he]
  rw [integral_div,integral_sub hi hj,integral_add hp.int (hp.int.comp_add_right t),
    integral_add_right_eq_self,hn]
  ring

omit [IsProbabilityMeasure P.law] in
theorem pair_eq (s v w : ℝ) :
    overlap volume (fun x => P.pdf s (x-v)) (fun x => P.pdf s (x-w)) =
      overlap volume (P.pdf s) (fun x => P.pdf s (x+(v-w))) := by
  unfold overlap
  conv_lhs => rw [← integral_add_right_eq_self _ v]
  simp only [add_sub_cancel_right,add_sub_assoc]

theorem pair_upper (s v w : ℝ) (hs : 0 ≤ s) :
    1 - overlap volume (fun x => P.pdf s (x-v)) (fun x => P.pdf s (x-w)) ≤
      P.upperConstant * cost P.κ s (v-w) := by
  rw [P.pair_eq,P.overlap_eq]
  exact P.hellinger_upper s _ hs

theorem overlap_upper (s t : ℝ) (hs : 0 ≤ s) :
    1 - overlap volume (P.pdf s) (fun x => P.pdf s (x-t)) ≤
      P.upperConstant * cost P.κ s t := by
  simpa [cost] using P.pair_upper s 0 t hs

assert_kernel_only overlap_eq
assert_kernel_only pair_upper
assert_kernel_only overlap_upper
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
