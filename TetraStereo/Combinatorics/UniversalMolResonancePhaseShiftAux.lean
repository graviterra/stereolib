import TetraStereo.Combinatorics.UniversalMolResonancePhasePanelBAux

/-! # Two exchange determinants in a common energy coordinate

The scalar singlet energy `A` serves as the origin. A shift `s` means
energy `A - s`. The cubic `P` and quartic `Q` share the quadratic `R`.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
noncomputable section

def A (x y z : ℝ) := -x - y/2 - 3*z/2
def d (x z : ℝ) := z*(x-z)
def a (x y z : ℝ) := 2*(x-z)+y
def b (x y z : ℝ) := (x+2*y+3*z)/2
def ell (x y z : ℝ) := (4*y-x-5*z)/2
def r (x y z : ℝ) := 4*z^2-(x-y)^2-y*z
def R (x y z s : ℝ) := s^2+4*z*s+r x y z
def P (x y z s : ℝ) := (s+a x y z)*R x y z s + 2*d x z*(ell x y z-s)
def Q (x y z s : ℝ) := (s+b x y z)*P x y z s - d x z*R x y z s

def shiftedDet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) :=
  (M - E • (1 : Matrix (Fin n) (Fin n) ℝ)).det

set_option maxHeartbeats 900000 in
theorem det_P (x y z s : ℝ) :
    shiftedDet (n := 3) (matrices x y z 2) (A x y z - s) = P x y z s := by
  rw [shiftedDet,Matrix.det_fin_three]
  simp only [matrices,cx,cy,cz,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,show (2 : Fin 3) = Fin.succ 1 by rfl,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  norm_num [Fin.ext_iff]
  unfold A P R a d ell r
  ring

set_option maxHeartbeats 3500000 in
theorem det_Q (x y z s : ℝ) :
    shiftedDet (n := 4) (matrices x y z 7) (A x y z - s) = Q x y z s := by
  rw [shiftedDet,PanelB.det4]
  simp only [matrices,cx,cy,cz,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,show (3 : Fin 4) = Fin.succ 2 by rfl,show (2 : Fin 4) = Fin.succ 1 by rfl,
    show (2 : Fin 3) = Fin.succ 1 by rfl,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  norm_num [Fin.ext_iff]
  unfold A Q P R a b d ell r
  ring

assert_kernel_only det_P
assert_kernel_only det_Q
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
