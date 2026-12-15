import TetraStereo.Combinatorics.UniversalChoiceAdamFace

/-!
# The three missing secondary–secondary distances

The six secondary sites form three opposite pairs. For any two such
pairs their four measured cross-distances recover the sum of the two
unknown squares up to one squared difference of residual sums. Invert
the three pair sums and group the measurements at each bridgehead.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Adam

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def starDifference (x y z : V) := ‖x-y‖^2 + ‖x-z‖^2 - ‖y-z‖^2

variable {δ η : ℝ} {p q r s x y z u v w : V}

theorem Star.rotate (h : Star η p x y z) : Star η p z x y := ⟨h.xz.flip,h.yz.flip,h.xy⟩

theorem Star.close (h : Star η p x y z) (hb : Bond δ p x) :
    |starDifference x y z - 8/3| ≤ 2*δ + 6*η := by
  rw [abs_le,starDifference,angle_span p x y,angle_span p x z,angle_span p y z]
  constructor <;> linarith only [abs_le.mp hb,abs_le.mp h.xy,abs_le.mp h.xz,abs_le.mp h.yz]

theorem opposite_pair (x w y v : V) :
    ‖x-w‖^2 + ‖y-v‖^2 + ‖x+w-(y+v)‖^2 =
    ‖x-y‖^2 + ‖x-v‖^2 + ‖w-y‖^2 + ‖w-v‖^2 := by
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right]
  ring

theorem opposite_identity (x y z u v w : V) :
    2 * ‖x-w‖^2 =
      starDifference x y z + starDifference x u v +
      starDifference w y u + starDifference w z v +
      (‖z+u-(y+v)‖^2 - ‖x+w-(y+v)‖^2 - ‖x+w-(z+u)‖^2) := by
  have bc := opposite_pair z u y v
  rw [norm_sub_rev z y,norm_sub_rev u y] at bc
  unfold starDifference
  linarith only [opposite_pair x w y v,opposite_pair x w z u,bc]

theorem add_square (x y : V) : ‖x+y‖^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) := by
  rw [norm_add_sq_real]
  linarith only [norm_sub_sq_real x y,sq_nonneg ‖x-y‖]

theorem opposite_error (m p q r s x y z u v w : V) :
    let t := edgeSquares m p q r s x y z u v w
    let e := ‖z+u-(y+v)‖^2 - ‖x+w-(y+v)‖^2 - ‖x+w-(z+u)‖^2
    (-(6*t)) ≤ e ∧ e ≤ 2*t := by
  let a := residual m p q x + residual m r s w
  let b := residual m p r y + residual m q s v
  let c := residual m p s z + residual m q r u
  have ab : a-b = x+w-(y+v) := by unfold a b residual; abel
  have ac : a-c = x+w-(z+u) := by unfold a c residual; abel
  have cb : c-b = z+u-(y+v) := by unfold c b residual; abel
  have h := correction a b c
  rw [ab,ac,cb] at h
  have hh : ‖a‖^2 + ‖b‖^2 + ‖c‖^2 ≤ 2 * edgeSquares m p q r s x y z u v w := by
    unfold a b c edgeSquares
    linarith only [add_square (residual m p q x) (residual m r s w),
      add_square (residual m p r y) (residual m q s v),
      add_square (residual m p s z) (residual m q r u)]
  dsimp only
  constructor <;> linarith only [h.1,h.2,hh]

def Opposite (δ η : ℝ) (x w : V) :=
  -(22*δ + 66*η) ≤ ‖x-w‖^2 - 16/3 ∧ ‖x-w‖^2 - 16/3 ≤ 10*δ + 30*η

theorem Local.opposite (h : Local δ η p q r s x y z u v w) : Opposite δ η x w := by
  have err := opposite_error (centroid p q r s) p q r s x y z u v w
  unfold Opposite
  constructor <;> linarith only [opposite_identity x y z u v w,err.1,err.2,h.edge_bound,
    abs_le.mp (h.fp.close h.pq.left),abs_le.mp (h.fq.close h.pq.right),
    abs_le.mp (h.fr.rotate.close h.rs.left),abs_le.mp (h.fs.rotate.close h.rs.right)]

theorem Local.opposite_exact (h : Local 0 0 p q r s x y z u v w) : ‖x-w‖^2 = 16/3 := by
  linarith only [h.opposite.1,h.opposite.2]

assert_kernel_only Star.close
assert_kernel_only opposite_pair
assert_kernel_only opposite_identity
assert_kernel_only opposite_error
assert_kernel_only Local.opposite
assert_kernel_only Local.opposite_exact

end TetraStereo.Combinatorics.Universal.Choice.Adam
