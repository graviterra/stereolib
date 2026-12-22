import TetraStereo.Engine.RingRotorSplitMatrixGap

/-! # A deterministic translation on the full Gaussian array -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ι : Type*} [Fintype ι] (S : Model ι) (x y : Phase ι) (q : Record ι)

lemma kick_sub (n : ℕ) :
    S.invKick n (S.rewind y q n) (q n) - S.invKick n (S.rewind x q n) (q n) =
    (S.noise n).symm (S.D n (S.gap x y q n) - S.gap x y q (n+1)) := by
  rw [S.gap_undo]
  simp only [invKick,gap,map_sub]
  abel

def initial := (S.noise 0).symm
  (S.D 0 (S.speed 0 x - S.speed 0 y) + (S.u x - S.u y))

lemma initial_sub :
    S.invKick 0 (S.rewind y q 0) (q 0) - S.invKick 0 (S.rewind x q 0) (q 0) =
    S.initial x y := by
  rw [S.kick_sub,S.gap_first,sub_neg_eq_add]
  rfl

lemma tail_sub (n : ℕ) :
    S.invKick (n+1) (S.rewind y q (n+1)) (q (n+1)) -
      S.invKick (n+1) (S.rewind x q (n+1)) (q (n+1)) =
    ((-1:ℝ)^(n+1)) • S.T (n+1) (S.u x - S.u y) := by
  rw [S.kick_sub,S.gap_step,sub_neg_eq_add,S.gap_product]
  simp only [T,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.add_apply,Nat.add_sub_cancel,map_smul,smul_add,map_add]

def shift (j : ι × ℕ) : ℝ :=
  match j.2 with
  | 0 => S.initial x y j.1
  | n+1 => ⟪S.row (j.1,n), S.u x - S.u y⟫_ℝ

theorem translate : S.read y q = S.shift x y + S.read x q := by
  funext j
  apply sub_eq_iff_eq_add.mp
  rcases j with ⟨i,_|n⟩
  · exact congrArg (fun v : E ι => v i) (S.initial_sub x y q)
  · simp only [shift,S.row_dot]
    exact congrArg (fun v : E ι => v i) (S.tail_sub x y q n)

theorem read_positions (w : Bath ι) :
    S.read y (S.positions x w) = S.shift x y + w := by
  rw [S.translate x y,S.recover x w]

theorem replay (w : Bath ι) : S.positions x w = S.positions y (S.shift x y + w) := by
  rw [← S.read_positions,S.regenerate y _]

theorem read_tail (w : Bath ι) (i : ι) (n : ℕ) :
    S.read S.reference (S.positions x w) (i,n+1) =
      ⟪S.row (i,n), S.u x⟫_ℝ + w (i,n+1) := by
  simp only [S.read_positions x S.reference,Pi.add_apply,shift,u_reference,sub_zero]

theorem read_first (w : Bath ι) (i : ι) :
    S.read S.reference (S.positions x w) (i,0) =
      (S.noise 0).symm (S.D 0 (S.speed 0 x) + S.u x) i + w (i,0) := by
  rw [S.read_positions x S.reference]
  have h : S.speed 0 S.reference = 0 := by simp [speed,reference,source]
  simp only [shift,Pi.add_apply,initial,h,u_reference,sub_zero]

assert_kernel_only translate
assert_kernel_only read_tail
assert_kernel_only read_first
assert_kernel_only replay
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
