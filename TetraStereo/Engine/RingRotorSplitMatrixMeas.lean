import TetraStereo.Engine.RingRotorSplitMatrixModel

/-! # Borel equivalence of the position and bath spaces at fixed launch -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ι : Type*} [Fintype ι] (S : Model ι) (x y : Phase ι) (q : Record ι)

omit [Fintype ι] in
theorem kick_meas (n : ℕ) : Measurable (fun w : Bath ι => kick w n) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i => measurable_pi_apply (i,n))

theorem speed_meas (n : ℕ) : Measurable (S.speed n) :=
  measurable_snd.add ((S.before_meas n).comp measurable_fst)

theorem orbit_meas (n : ℕ) : Measurable (fun w => S.orbit x w n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hu := (S.speed_meas n).comp ih
    have ht := ((S.D n).continuous.measurable.comp hu).add
      ((S.noise n).continuous.measurable.comp (kick_meas n))
    have hy := (ih.fst.add ((S.A n).continuous.measurable.comp hu)).add
      ((S.B n).continuous.measurable.comp ht)
    exact hy.prodMk (ht.add ((S.after_meas n).comp hy))

theorem measurable_positions : Measurable (S.positions x) :=
  measurable_pi_lambda _ fun n => (S.orbit_meas x (n+1)).fst

lemma undo_meas (n : ℕ) {Y : Type*} [MeasurableSpace Y] {u : Y → Phase ι} {v : Y → E ι}
    (hp : Measurable u) (hq : Measurable v) :
    Measurable (fun y => S.undo n (u y) (v y)) :=
  (S.B n).symm.continuous.measurable.comp
    (hq.sub (hp.fst.add ((S.A n).continuous.measurable.comp ((S.speed_meas n).comp hp))))

theorem rewind_meas (n : ℕ) : Measurable (fun p => S.rewind x p n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h := measurable_pi_apply (X := fun _ : ℕ => E ι) n
    exact h.prodMk ((S.undo_meas n ih h).add ((S.after_meas n).comp h))

theorem measurable_read : Measurable (S.read x) := by
  refine measurable_pi_lambda _ fun t => ?_
  have hr := S.rewind_meas x t.2
  have h := measurable_pi_apply (X := fun _ : ℕ => E ι) t.2
  have hk := (S.noise t.2).symm.continuous.measurable.comp
    ((S.undo_meas t.2 hr h).sub
      ((S.D t.2).continuous.measurable.comp ((S.speed_meas t.2).comp hr)))
  exact (EuclideanSpace.proj t.1).continuous.measurable.comp hk

def experiment : Bath ι ≃ᵐ Record ι where
  toFun := S.positions x
  invFun := S.read x
  left_inv := S.recover x
  right_inv := S.regenerate x
  measurable_toFun := S.measurable_positions x
  measurable_invFun := S.measurable_read x

assert_kernel_only measurable_positions
assert_kernel_only measurable_read
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
