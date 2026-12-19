import TetraStereo.Combinatorics.UniversalMolValenceFrameCone

/-!
# A perpendicular fourth position gives exactly the same handedness

IUPAC Blue Book P-93.3.3.2 specifies perpendicular placement, and
P-93.3.4.1 addresses the low priority of the phantom position
(https://iupac.qmul.ac.uk/BlueBook/P9.html#93030302). We explicitly
choose the outward direction. No priority ranking is performed here.

The normal to the ligand plane need not lie in the negative cone.
The elimination preserves the sign for every position in the same
open half-space as the centre. Among them is a position displaced
from the centre perpendicular to the ligand plane, further away
from the plane. The strict side condition excludes planar centres.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Frame
open OneCenter HexagonStrip
open MolFrame (Agrees volume)
open scoped InnerProductSpace

noncomputable def normal (a b c : V) := cp (a-c) (b-c)
noncomputable def height (o a b c : V) := ⟪o-c,normal a b c⟫_ℝ

def SameSide (o h a b c : V) := 0 < height o a b c * height h a b c

/-- The displacement from the centre is orthogonal to the plane
and points away from it, with a strictly nonzero initial height. -/
def Outward (o h a b c : V) :=
  ⟪h-o,a-c⟫_ℝ = 0 ∧ ⟪h-o,b-c⟫_ℝ = 0 ∧
    0 < height o a b c * (height h a b c - height o a b c)

theorem ordered_height (incoming : Bool) (o a b c : V) :
    (ordering incoming o a b c).orientedVolume =
      if incoming then -height o a b c else height o a b c := by
  cases incoming <;> simp [ordering,volume,det,height,normal,cp,PiLp.inner_apply,
    Fin.sum_univ_succ] <;> ring

theorem at_centre (incoming : Bool) (t : TetrahedralInputParity) (o a b c : V) :
    Pyramid incoming t o a b c ↔ Agrees t (ordering incoming o a b c) := by
  have e := parity_iff incoming t o a b c (x:=0) (y:=0) (z:=0) (by norm_num)
  rw [pyramid_iff]
  simpa only [virtualPoint,zero_smul,add_zero,sub_zero] using e.symm

theorem same_side_iff {o h a b c : V} (e : SameSide o h a b c)
    (incoming : Bool) (t : TetrahedralInputParity) :
    Agrees t (ordering incoming h a b c) ↔ Pyramid incoming t o a b c := by
  rw [at_centre]
  unfold SameSide at e
  rcases mul_pos_iff.mp e with ⟨u,v⟩|⟨u,v⟩ <;>
    cases incoming <;> cases t <;> simp [Agrees,ordered_height] <;> constructor <;> intro h <;> linarith only [u,v,h]

theorem outward_side {o h a b c : V} (e : Outward o h a b c) : SameSide o h a b c := by
  unfold SameSide
  nlinarith only [e.2.2,sq_nonneg (height o a b c)]

noncomputable def liftPoint (o a b c : V) := o + height o a b c • normal a b c

theorem lifted {o a b c : V} (nz : height o a b c ≠ 0) :
    Outward o (liftPoint o a b c) a b c := by
  have nonzero : normal a b c ≠ 0 := by
    intro h
    exact nz (by rw [height,h,inner_zero_right])
  have e (x y : V) : ⟪cp x y,x⟫_ℝ = 0 ∧ ⟪cp x y,y⟫_ℝ = 0 := by
    constructor <;> simp [cp,PiLp.inner_apply,Fin.sum_univ_succ] <;> ring
  have eq : liftPoint o a b c - o = height o a b c • normal a b c := by
    rw [liftPoint,add_sub_cancel_left]
  unfold Outward
  rw [eq,real_inner_smul_left,real_inner_smul_left]
  refine ⟨?_,?_,?_⟩
  · rw [normal,(e _ _).1,mul_zero]
  · rw [normal,(e _ _).2,mul_zero]
  have v : height (liftPoint o a b c) a b c - height o a b c =
      height o a b c * ‖normal a b c‖^2 := by
    unfold height
    rw [← inner_sub_left,sub_sub_sub_cancel_right,eq,real_inner_smul_left,real_inner_self_eq_norm_sq]
    rfl
  rw [v,← mul_assoc,← sq]
  exact mul_pos (sq_pos_of_ne_zero nz) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nonzero))

theorem perpendicular_iff (incoming : Bool) (t : TetrahedralInputParity) (o a b c : V) :
    (∃ h, Outward o h a b c ∧ Agrees t (ordering incoming h a b c)) ↔
      Pyramid incoming t o a b c := by
  constructor
  · rintro ⟨h,e,a⟩
    exact (same_side_iff (outward_side e) ..).mp a
  intro fit
  have nz : height o a b c ≠ 0 := by
    have at_o := (at_centre ..).mp fit
    intro bad
    cases t <;> simp [Agrees,ordered_height,bad] at at_o
  exact ⟨_,lifted nz,(same_side_iff (outward_side (lifted nz)) ..).mpr fit⟩

assert_kernel_only ordered_height
assert_kernel_only at_centre
assert_kernel_only same_side_iff
assert_kernel_only outward_side
assert_kernel_only lifted
assert_kernel_only perpendicular_iff
end TetraStereo.Combinatorics.UniversalStereo.Valence.Frame
