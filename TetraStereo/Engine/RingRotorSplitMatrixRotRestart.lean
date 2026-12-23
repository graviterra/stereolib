import TetraStereo.Engine.RingRotorSplitMatrixRotBath

/-! # Restart of actual positions and the projected level at an arbitrary time -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Joint
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L)


open MeasureTheory ProbabilityTheory Power GaussianBound


def later (S : Model (Fin 2)) (n : ℕ) : Model (Fin 2) where
  A k := S.A (n+k)
  B k := S.B (n+k)
  D k := S.D (n+k)
  noise k := S.noise (n+k)
  before k := S.before (n+k)
  after k := S.after (n+k)
  before_meas k := S.before_meas (n+k)
  after_meas k := S.after_meas (n+k)

def dropBath (n : ℕ) (w : Bath (Fin 2)) (j : Fin 2 × ℕ) := w (j.1,n+j.2)

lemma measurable_dropBath (n : ℕ) : Measurable (dropBath n) := by
  unfold dropBath
  fun_prop

lemma later_zero (S : Model (Fin 2)) : later S 0 = S := by
  simp [later]

lemma dropBath_zero : dropBath 0 = id := by
  funext w j
  simp [dropBath]

lemma restart_orbit (n : ℕ) (x : Phase (Fin 2)) (w : Bath (Fin 2)) (k : ℕ) :
    (later S n).orbit (S.orbit x w n) (dropBath n w) k = S.orbit x w (n+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit,ih,Nat.add_succ n k,orbit]; rfl

theorem restart_positions (n : ℕ) (x : Phase (Fin 2)) (w : Bath (Fin 2)) (k : ℕ) :
    (later S n).positions (S.orbit x w n) (dropBath n w) k = S.positions x w (n+k) :=
  congrArg Prod.fst (restart_orbit n x w (k+1))

theorem restart_P (n k : ℕ) (v : Plane) :
    (later S n).P k v = S.P (n+k) (H.inverse n v) := by
  induction k with
  | zero => exact (H.cancel_right n v).symm
  | succ k ih =>
    rw [P,ContinuousLinearMap.comp_apply,ih,Nat.add_succ n k,P]
    rfl

theorem restart_T (n k : ℕ) (v : Plane) :
    (later S n).T (k+1) v = S.T (n+k+1) (H.inverse n v) := by
  simp only [T,ContinuousLinearMap.comp_apply,Nat.add_sub_cancel,restart_P (H:=H)]
  rfl

def level (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ) (n : ℕ) (x : Phase (Fin 2)) :=
  H.inverseRow L n ((later S n).u x)

lemma level_zero (x : Phase (Fin 2)) : level H L 0 x = L (S.u x) := by
  have he : H.inverse 0 (S.u x) = S.u x := H.cancel_left 0 (S.u x)
  change (-1:ℝ)^0 * L (H.inverse 0 (S.u x)) = _
  rw [pow_zero,one_mul,he]

def sectionAt (S : Model (Fin 2)) (a : Plane) (n : ℕ) (t : ℝ) :=
  (later S n).source (((-1:ℝ)^n*t) • S.P n a)

lemma measurable_sectionAt (n : ℕ) : Measurable (sectionAt S a n) :=
  (later S n).measurable_source.comp (by fun_prop)

include J in
theorem level_section (n : ℕ) (t : ℝ) :
    level H L n (sectionAt S a n t) = t := by
  simp only [level,sectionAt,u_source,Planar.inverseRow,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,map_smul,H.cancel_left,J.unit,smul_eq_mul,mul_one]
  rw [mul_right_comm,← sq,← pow_mul,mul_comm n 2,pow_mul,neg_sq,one_pow,one_pow,one_mul]

assert_kernel_only restart_positions
assert_kernel_only restart_T
assert_kernel_only level_section
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
