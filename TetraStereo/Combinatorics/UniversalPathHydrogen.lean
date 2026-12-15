import TetraStereo.Combinatorics.UniversalPathCycleHands
import TetraStereo.Combinatorics.HexagonNormal

/-! # Exact completion of a tetrahedral methylene star

The two directions below have carbon-bond length. A common positive
factor r changes the length of the two hydrogen bonds only. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def Ideal (u v w : V) : Prop :=
  ‖w‖^2 = 3/2 ∧ ⟪u,w⟫_ℝ = -1/2 ∧ ⟪v,w⟫_ℝ = -1/2

def ray (u v : V) (e : Bool) : V :=
  (-1/2 : ℝ) • (u+v) + (if e then s else -s) • cp u v

structure Pair (u v : V) : Prop where
  first : ‖u‖^2 = 3/2
  second : ‖v‖^2 = 3/2
  dot : ⟪u,v⟫_ℝ = -1/2

variable {u v : V}

private theorem ortho (x y : V) :
    ⟪x,cp x y⟫_ℝ = 0 ∧ ⟪y,cp x y⟫_ℝ = 0 := by
  constructor <;> simp [cp,PiLp.inner_apply,Fin.sum_univ_succ] <;> ring

theorem Pair.area (g : Pair u v) : ⟪cp u v,cp u v⟫_ℝ = 2 := by
  have h := cp_norm u v
  rw [g.first,g.second,g.dot] at h
  rw [real_inner_self_eq_norm_sq]
  linarith

private theorem ray_pair (g : Pair u v) (x y : ℝ) :
    ⟪(-1/2 : ℝ) • (u+v) + x • cp u v, (-1/2 : ℝ) • (u+v) + y • cp u v⟫_ℝ =
      1/2 + x*y*2 := by
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm u v, real_inner_comm u (cp u v),real_inner_comm v (cp u v),
    g.dot,(ortho u v).1,(ortho u v).2,g.area,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,g.first,g.second]
  ring

theorem ray_ideal (g : Pair u v) (e : Bool) : Ideal u v (ray u v e) := by
  refine ⟨?_,?_,?_⟩
  · rw [← real_inner_self_eq_norm_sq, ray, ray_pair g]
    cases e <;> simp <;> linarith [s_sq]
  · rw [ray,inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_add_right,
      (ortho u v).1,g.dot,real_inner_self_eq_norm_sq,g.first]
    ring
  rw [ray,inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_add_right,
    (ortho u v).2,real_inner_comm u v,g.dot,real_inner_self_eq_norm_sq,g.second]
  ring

theorem ray_dot (g : Pair u v) : ⟪ray u v true,ray u v false⟫_ℝ = -1/2 := by
  rw [ray,ray,ray_pair g]
  simp
  linarith [s_sq]

theorem ray_only (g : Pair u v) {w : V} (hw : Ideal u v w) :
    ∃ e, w = ray u v e := by
  let t := w - (-1/2 : ℝ) • (u+v)
  let n := cp u v
  have tu : ⟪t,u⟫_ℝ = 0 := by
    unfold t
    rw [real_inner_comm,inner_sub_right,hw.2.1,
      real_inner_smul_right,inner_add_right,g.dot,real_inner_self_eq_norm_sq,g.first]
    ring
  have tv : ⟪t,v⟫_ℝ = 0 := by
    unfold t
    rw [real_inner_comm,inner_sub_right,hw.2.2,real_inner_smul_right,inner_add_right,
      real_inner_comm u v,g.dot,real_inner_self_eq_norm_sq,g.second]
    ring
  have zt : cp t n = 0 := by simp [n,triple_cp,tu,tv]
  have z2 : cp n (cp t n) = 0 := by
    rw [zt]
    ext i
    fin_cases i <;> simp [cp]
  let x := ⟪n,t⟫_ℝ / 2
  have vec : w = (-1/2 : ℝ) • (u+v) + x • cp u v := by
    rw [triple_cp, show ⟪n,n⟫_ℝ = 2 from g.area,sub_eq_zero] at z2
    have teq : t = x • n := by
      calc
        _ = (1/2 : ℝ) • ((2 : ℝ) • t) := by rw [smul_smul]; norm_num
        _ = x • n := by rw [z2,smul_smul]; unfold x; congr 1; ring
    exact (sub_eq_iff_eq_add'.mp teq)
  have norm := hw.1
  rw [vec,← real_inner_self_eq_norm_sq,ray_pair g] at norm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x^2 = s^2 by linarith [s_sq]) with pos|neg
  · exact ⟨true,by simpa [ray,pos] using vec⟩
  exact ⟨false,by simpa [ray,neg] using vec⟩

def left (f : Bool) (i : Label) := point f (i+1) - point f i
def right (f : Bool) (i : Label) := point f (i-1) - point f i

theorem neighbors (f : Bool) (i : Label) : Pair (left f i) (right f i) := by
  have l : ‖left f i‖^2 = 3/2 := by rw [left,norm_sub_rev]; exact edge f i
  have r : ‖right f i‖^2 = 3/2 := by
    have e := edge f (i-1)
    rw [sub_add_cancel] at e
    exact e
  refine ⟨l,r,?_⟩
  have d := norm_sub_sq_real (left f i) (right f i)
  rw [l,r,left,right,sub_sub_sub_cancel_right,norm_sub_rev] at d
  have a := angle f (i-1)
  rw [show i-1+2=i+1 by rw [show (2:Label)=1+1 by decide,← add_assoc,sub_add_cancel],D] at a
  unfold left right
  linarith

assert_kernel_only ray_ideal
assert_kernel_only ray_only
assert_kernel_only ray_dot
assert_kernel_only neighbors

end
end TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
