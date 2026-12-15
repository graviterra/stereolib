import TetraStereo.Combinatorics.UniversalGuardSquare
import TetraStereo.Combinatorics.UniversalGuardSeries

/-!
# The sign of the four-ring volume is forced without a strict bend test

Only the two ordered junctions, the long bridge, and a lower bound on
the X-Y separation are used. W is a signed volume of four ring sites.
It is not a local tetrahedral CIP label.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open Site HexagonStrip
open scoped InnerProductSpace

def W (p : Pose) := det (p B-p X) (p C-p X) (p Y-p X)

def Hands (p : Pose) :=
  det (p B-p X) (p C-p X) (p U-p X) < 0 ∧
  0 < det (p B-p Y) (p C-p Y) (p V'-p Y)

def Turns (p : Pose) (r t : ℝ) := Skeleton p r t ∧ Hands p ∧ 1 ≤ ‖p X-p Y‖

variable {p : Pose} {r t : ℝ}

theorem angular (h : Skeleton p r t) :
    w p = 1 - ⟪p B-p X,p Y-p X⟫_ℝ ∧ ‖p X-p Y‖^2 = 2*(1-w p) := by
  have e : w p = 1 - ⟪p B-p X,p Y-p X⟫_ℝ := by
    rw [w,show p X-p B = -(p B-p X) by abel,
      show p Y-p B = p Y-p X-(p B-p X) by abel,inner_neg_left,inner_sub_right,h.left.xx]
    ring
  have g : Frame (p B-p X-(p Y-p X)) (p C-p X-(p Y-p X)) (p V'-p Y) := by
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact h.right
  refine ⟨e,?_⟩
  rw [norm_sub_rev,← real_inner_self_eq_norm_sq,(projections h.left g).2,e]
  ring

theorem signed (h : Skeleton p r t) (u : Hands p) :
    W p ^ 2 = 2*w p*(1-w p) ∧ r^2 + 2*t*r - 1 = 2*w p + 4*W p := by
  have f := h.left
  have g : Frame (p B-p X-(p Y-p X)) (p C-p X-(p Y-p X)) (p V'-p Y) := by
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact h.right
  have l := f.sign.resolve_left (by linarith [u.1])
  have k := g.sign.resolve_right (by
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]; linarith [u.2])
  have a := arms f g
  have b := f.dual (p Y-p X)
  have d := g.dual (p Y-p X)
  rw [l,k] at a
  rw [l,neg_one_mul] at b
  rw [k,one_mul,translate_det] at d
  have z := distance f g
  rw [show p U-p X-(p Y-p X+(p V'-p Y)) = p U-p V' by abel,h.link] at z
  rw [(angular h).1,W]
  constructor
  · have e := f.offset g
    rw [← b,neg_sq] at e
    linarith only [e]
  linarith only [a,b,d,z]

theorem side {u v d : ℝ} (sq : v^2 = 2*u*(1-u)) (le : u ≤ 1/2)
    (eq : d = 2*u + 4*v) :
    (v < 0 ↔ d < 0) ∧ (v = 0 ↔ d = 0) ∧ (0 < v ↔ 0 < d) := by
  have lo : 0 ≤ u := by nlinarith [sq_nonneg v,sq_nonneg u]
  have hv : u^2 ≤ v^2 := by nlinarith [mul_nonneg lo (sub_nonneg.mpr le)]
  rcases lt_trichotomy 0 v with a|a|a
  · have pos : 0 < d := by linarith
    exact ⟨iff_of_false a.not_gt pos.not_gt,iff_of_false a.ne' pos.ne',iff_of_true a pos⟩
  · have e : d = 0 := by nlinarith
    simp [← a,e]
  have h : u ≤ -v := by nlinarith
  have neg : d < 0 := by linarith
  exact ⟨iff_of_true a neg,iff_of_false a.ne neg.ne,iff_of_false a.not_gt neg.not_gt⟩

theorem order {n : ℕ} (hn : 20 ≤ n) (hr : r ∈ interval n)
    (h : Turns p r (tilt n)) :
    (W p < 0 ↔ r < exception n) ∧ (W p = 0 ↔ r = exception n) ∧
      (0 < W p ↔ exception n < r) := by
  have e : w p ≤ 1/2 := by nlinarith [(angular h.1).2,h.2.2]
  obtain ⟨a,b⟩ := signed h.1 h.2.1
  obtain ⟨l,u,v⟩ := side a e b
  have mem : exception n ∈ interval n := ⟨(interior hn).1.le,(interior hn).2.le⟩
  have pos := (interval_bounds hn hr).1
  have f := (exception_iff hn mem).mpr rfl
  have gt : 0 < r + exception n + 2*tilt n := by
    linarith [(interval_bounds hn mem).1,(tilt_bounds hn).1]
  have id : r^2 + 2*tilt n*r - 1 =
      (r-exception n)*(r + exception n + 2*tilt n) := by linarith only [f]
  rw [l,u,v,id]
  simp [mul_neg_iff,gt,gt.not_gt,gt.ne',sub_neg,sub_pos,sub_eq_zero]

assert_kernel_only angular
assert_kernel_only signed
assert_kernel_only side
assert_kernel_only order
end TetraStereo.Combinatorics.Universal.Guard.Bridge
