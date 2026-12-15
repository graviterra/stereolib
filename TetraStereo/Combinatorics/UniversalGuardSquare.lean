import TetraStereo.Combinatorics.UniversalGuardFrame
import Mathlib.Tactic.DeriveFintype

/-! # A common seven-site obstruction inside an eight-site cube -/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open HexagonStrip
open scoped InnerProductSpace

inductive Site where
  | B | C | X | Y | U | V' | A | D
  deriving Fintype, DecidableEq, Repr
open Site
abbrev Pose := Site → V

def w (p : Pose) := ⟪p X - p B,p Y - p B⟫_ℝ

/-- The three arms at X, the three at Y, and the two edges through A. -/
structure Skeleton (p : Pose) (r t : ℝ) : Prop where
  left : Frame (p B-p X) (p C-p X) (p U-p X)
  right : Frame (p B-p Y) (p C-p Y) (p V'-p Y)
  ua : ‖p U-p A‖^2 = 1
  va : ‖p V'-p A‖^2 = r^2
  turn : ⟪p U-p A,p V'-p A⟫_ℝ = -t*r

def SquareTest (p : Pose) := 0 < w p ∧ w p < 1/50

def Full (p : Pose) (r t : ℝ) :=
  Function.Injective p ∧ Skeleton p r t ∧ SquareTest p ∧
  ‖p B-p A‖^2 = 1 ∧ ‖p C-p D‖^2 = 1 ∧ ‖p U-p D‖^2 = 1 ∧ ‖p V'-p D‖^2 = 1 ∧
  det (p B-p X) (p C-p X) (p U-p X) < 0 ∧
  0 < det (p B-p Y) (p C-p Y) (p V'-p Y)

variable {p : Pose} {r t : ℝ}

theorem Skeleton.link (h : Skeleton p r t) :
    ‖p U-p V'‖^2 = 1 + r^2 + 2*t*r := by
  have e := norm_sub_sq_real (p U-p A) (p V'-p A)
  rw [sub_sub_sub_cancel_right,h.ua,h.va,h.turn] at e
  linarith only [e]

theorem Skeleton.obstruction (h : Skeleton p r t) (lo : 0 < w p) (hi : w p ≤ 1/2) :
    r^2 + 2*t*r ≠ 1 := by
  have g : Frame (p B-p X-(p Y-p X)) (p C-p X-(p Y-p X)) (p V'-p Y) := by
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact h.right
  have e : w p = 1 - ⟪p B-p X,p Y-p X⟫_ℝ := by
    rw [w,show p X-p B = -(p B-p X) by abel,
      show p Y-p B = p Y-p X-(p B-p X) by abel,
      inner_neg_left,inner_sub_right,h.left.xx]
    ring
  rw [e] at lo hi
  have bad := excluded h.left g lo hi
  rw [show p U-p X-(p Y-p X+(p V'-p Y)) = p U-p V' by abel,h.link] at bad
  exact fun b => bad (by linarith)

theorem necessary (h : Full p r t) : r^2 + 2*t*r ≠ 1 :=
  h.2.1.obstruction h.2.2.1.1 (h.2.2.1.2.le.trans (by norm_num))

/-- Write coordinates in units of 1/√2 along the first and third axes. -/
def R : ℝ := Real.sqrt (1/2)
theorem R2 : R^2 = 1/2 := Real.sq_sqrt (by norm_num)
theorem Rpos : 0 < R := Real.sqrt_pos.mpr (by norm_num)
def pt (a b c : ℝ) : V := !₂[R*a,b,R*c]

theorem dot (a b c d e f x y z i j k : ℝ) :
    ⟪pt a b c - pt d e f,pt x y z - pt i j k⟫_ℝ =
      (a-d)*(x-i)/2+(b-e)*(y-j)+(c-f)*(z-k)/2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  change (R*x-R*i)*(R*a-R*d)+(y-j)*(b-e)+(R*z-R*k)*(R*c-R*f) = _
  linear_combination ((a-d)*(x-i)+(c-f)*(z-k))*R2

theorem dist2 (a b c d e f : ℝ) :
    ‖pt a b c - pt d e f‖^2 = (a-d)^2/2+(b-e)^2+(c-f)^2/2 := by
  rw [← real_inner_self_eq_norm_sq,dot]
  ring

def layout (m c s q h k j l : ℝ) : Pose
  | B => pt 0 0 1
  | C => pt 0 0 (-1)
  | X => pt c (-s) 0
  | Y => pt (-c) (-s) 0
  | U => pt m (c-s) 0
  | V' => pt (-m) (c-s) 0
  | A => pt (m-q) (c-s+h) k
  | D => pt 0 (c-s+j) (-l)

variable (m c s q h k j l : ℝ)

theorem junctions (a : c^2+2*s^2=1) (e : m=c+2*s) :
    let p := layout m c s q h k j l
    Frame (p B-p X) (p C-p X) (p U-p X) ∧
    Frame (p B-p Y) (p C-p Y) (p V'-p Y) ∧ w p = 2*s^2 := by
  subst m
  dsimp [w,layout]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    rw [dot] <;> linarith only [a]

private theorem volume (a b d : ℝ) :
    det (pt 0 0 1-pt a (-b) 0) (pt 0 0 (-1)-pt a (-b) 0)
      (pt d (c-b) 0-pt a (-b) 0) = -a*c - (d-a)*b := by
  change (R*0-R*a)*((0- -b)*(R*0-R*0)-(R*(-1)-R*0)*(c-b- -b)) +
    (0- -b)*((R*(-1)-R*0)*(R*d-R*a)-(R*0-R*a)*(R*0-R*0)) +
    (R*1-R*0)*((R*0-R*a)*(c-b- -b)-(0- -b)*(R*d-R*a)) = _
  linear_combination (-2*a*c-2*(d-a)*b)*R2

theorem hands (a : c^2+2*s^2=1) (e : m=c+2*s) :
    let p := layout m c s q h k j l
    det (p B-p X) (p C-p X) (p U-p X) = -1 ∧
    det (p B-p Y) (p C-p Y) (p V'-p Y) = 1 := by
  subst m
  dsimp [layout]
  rw [volume,volume]
  constructor <;> linarith only [a]

assert_kernel_only Skeleton.obstruction
assert_kernel_only necessary
assert_kernel_only junctions
assert_kernel_only hands
end TetraStereo.Combinatorics.Universal.Guard.Bridge
