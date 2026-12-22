import TetraStereo.Engine.RingRotorInnovation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.Abel

/-! # Split dynamics with matrix drifts and matrix thermostat -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch

abbrev E (ι : Type*) := EuclideanSpace ℝ ι
abbrev Phase (ι : Type*) := E ι × E ι
abbrev Bath (ι : Type*) := ι × ℕ → ℝ
abbrev Record (ι : Type*) := ℕ → E ι

/-- Constant-in-state matrix schedule with Borel kick maps. The A and D
matrices need not be invertible or commute with the other matrices. -/
structure Model (ι : Type*) [Fintype ι] where
  A : ℕ → E ι →L[ℝ] E ι
  B : ℕ → E ι ≃L[ℝ] E ι
  D : ℕ → E ι →L[ℝ] E ι
  noise : ℕ → E ι ≃L[ℝ] E ι
  before : ℕ → E ι → E ι
  after : ℕ → E ι → E ι
  before_meas : ∀ n, Measurable (before n)
  after_meas : ∀ n, Measurable (after n)

namespace Model
variable {ι : Type*} [Fintype ι] (S : Model ι) (x : Phase ι) (w : Bath ι) (q : Record ι)

def kick (w : Bath ι) (n : ℕ) : E ι := WithLp.toLp 2 (fun i => w (i,n))

def speed (n : ℕ) (p : Phase ι) := p.2 + S.before n p.1

def increment (n : ℕ) (p : Phase ι) (z : E ι) := S.D n (S.speed n p) + S.noise n z

def step (n : ℕ) (p : Phase ι) (z : E ι) : Phase ι :=
  let t := S.increment n p z
  let y := p.1 + S.A n (S.speed n p) + S.B n t
  (y, t + S.after n y)

def orbit : ℕ → Phase ι
  | 0 => x
  | n+1 => S.step n (orbit n) (kick w n)

def positions (n : ℕ) := (S.orbit x w (n+1)).1

def undo (n : ℕ) (p : Phase ι) (y : E ι) :=
  (S.B n).symm (y - (p.1 + S.A n (S.speed n p)))

def rewind : ℕ → Phase ι
  | 0 => x
  | n+1 => (q n, S.undo n (rewind n) (q n) + S.after n (q n))

def invKick (n : ℕ) (p : Phase ι) (y : E ι) :=
  (S.noise n).symm (S.undo n p y - S.D n (S.speed n p))

def read (t : ι × ℕ) : ℝ := S.invKick t.2 (S.rewind x q t.2) (q t.2) t.1

theorem undo_step (n : ℕ) (p : Phase ι) (z : E ι) :
    S.undo n p (S.step n p z).1 = S.increment n p z := by
  simp only [step,undo, add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]

theorem rewind_positions (n : ℕ) : S.rewind x (S.positions x w) n = S.orbit x w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rewind,ih,positions,orbit,S.undo_step]
    rfl

theorem recover : Function.LeftInverse (S.read x) (S.positions x) := by
  intro v
  funext t
  simp only [read,invKick,rewind_positions,positions,orbit,S.undo_step,increment,
    add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem step_undo (n : ℕ) (p : Phase ι) (y : E ι) :
    S.step n p (S.invKick n p y) = (y,S.undo n p y + S.after n y) := by
  have ht : S.increment n p (S.invKick n p y) = S.undo n p y := by
    simp [increment,invKick]
  simp [step,ht,undo]

theorem orbit_read (n : ℕ) : S.orbit x (S.read x q) n = S.rewind x q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hk : kick (S.read x q) n = S.invKick n (S.rewind x q n) (q n) := rfl
    rw [orbit,ih,hk,S.step_undo,rewind]

theorem regenerate : Function.RightInverse (S.read x) (S.positions x) := by
  intro r
  funext n
  rw [positions,orbit_read,rewind]

assert_kernel_only recover
assert_kernel_only regenerate
end Model
end TetraStereo.Engine.RingSaddle.MatrixLaunch
