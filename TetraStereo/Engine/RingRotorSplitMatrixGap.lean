import TetraStereo.Engine.RingRotorSplitMatrixMeas

/-! # Launch gaps through arbitrary ordered products of matrix drifts -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ι : Type*} [Fintype ι] (S : Model ι) (x y : Phase ι) (q : Record ι)

def u : E ι := (S.B 0).symm (x.1 + S.A 0 (S.speed 0 x))

def source (z : E ι) : Phase ι := (S.B 0 z, -S.before 0 (S.B 0 z))
def reference : Phase ι := S.source 0

lemma measurable_u : Measurable S.u :=
  (S.B 0).symm.continuous.measurable.comp
    (measurable_fst.add ((S.A 0).continuous.measurable.comp (S.speed_meas 0)))

lemma measurable_source : Measurable S.source :=
  (S.B 0).continuous.measurable.prodMk
    ((S.before_meas 0).comp (S.B 0).continuous.measurable).neg

@[simp] theorem u_source (z : E ι) : S.u (S.source z) = z := by
  simp [u,source,speed]

@[simp] theorem u_reference : S.u S.reference = 0 := S.u_source 0

/-- The product P n is R n applied last. The first matrix R 0 only enters u. -/
def R (n : ℕ) : E ι →L[ℝ] E ι := (S.B n).symm.toContinuousLinearMap.comp (S.A n)

def P : ℕ → E ι →L[ℝ] E ι
  | 0 => ContinuousLinearMap.id ℝ _
  | n+1 => (S.R (n+1)).comp (P n)

def T (n : ℕ) : E ι →L[ℝ] E ι :=
  (S.noise n).symm.toContinuousLinearMap.comp ((S.D n + S.R n).comp (S.P (n-1)))

/-- A signed row for each bath channel after the first frame. Tail index
(i,n) corresponds to (i,n+1) on the original Gaussian array. -/
def row (j : ι × ℕ) : E ι :=
  (InnerProductSpace.toDual ℝ (E ι)).symm
    ((EuclideanSpace.proj j.1).comp (((-1:ℝ)^(j.2+1)) • S.T (j.2+1)))

lemma row_dot (i : ι) (n : ℕ) (z : E ι) :
    ⟪S.row (i,n), z⟫_ℝ = (((-1:ℝ)^(n+1)) • S.T (n+1) z) i := by
  rw [row,InnerProductSpace.toDual_symm_apply]
  rfl

def gap (n : ℕ) := S.speed n (S.rewind x q n) - S.speed n (S.rewind y q n)

theorem gap_undo (n : ℕ) :
    S.gap x y q (n+1) =
    S.undo n (S.rewind x q n) (q n) - S.undo n (S.rewind y q n) (q n) := by
  simp only [gap,rewind,speed,add_sub_add_right_eq_sub]

theorem gap_first : S.gap x y q 1 = -(S.u x - S.u y) := by
  rw [gap_undo,rewind,rewind]
  simp only [undo,u,map_sub]
  abel

theorem gap_step (n : ℕ) :
    S.gap x y q (n+2) = -S.R (n+1) (S.gap x y q (n+1)) := by
  rw [gap_undo]
  simp only [undo,gap,R,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,rewind,map_sub,map_add]
  abel

theorem gap_product (n : ℕ) :
    S.gap x y q (n+1) = ((-1:ℝ)^(n+1)) • S.P n (S.u x - S.u y) := by
  induction n with
  | zero => simp [gap_first,P]
  | succ n ih =>
    rw [gap_step,ih,map_smul,P,ContinuousLinearMap.comp_apply,pow_succ _ (n+1),mul_neg_one,neg_smul]

assert_kernel_only u_source
assert_kernel_only gap_product
assert_kernel_only row_dot
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
