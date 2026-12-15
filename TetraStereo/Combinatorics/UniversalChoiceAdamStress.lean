import TetraStereo.Combinatorics.HexagonStress
import Mathlib.Tactic.Module

/-!
# An affine sum of squares for a subdivided tetrahedron

The bridgeheads are p,q,r,s. The secondary sites x,y,z,u,v,w subdivide
pq,pr,ps,qr,qs,rs respectively. The identity applies to arbitrary
positions in any real inner product space. It extends the centered
corner calculation of ContactAdamantane and the centered stress
identity of HexagonStress to an arbitrary trial center.
No positivity of distances, injectivity or local geometry is assumed.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Adam

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def centroid (p q r s : V) := (1/4:ℝ) • (p + q + r + s)

theorem centered (p q r s : V) :
    let m := centroid p q r s
    (p-m) + (q-m) + (r-m) + (s-m) = 0 := by
  unfold centroid
  dsimp only
  module

def bridge (p q x : V) := ‖x-p‖^2 + ‖x-q‖^2

def fan (x y z : V) := ‖x-y‖^2 + ‖x-z‖^2 + ‖y-z‖^2

def bondSum (p q r s x y z u v w : V) :=
  bridge p q x + bridge p r y + bridge p s z +
  bridge q r u + bridge q s v + bridge r s w

def spanSum (p q r s x y z u v w : V) :=
  ‖p-q‖^2 + ‖p-r‖^2 + ‖p-s‖^2 + ‖q-r‖^2 + ‖q-s‖^2 + ‖r-s‖^2 +
  fan x y z + fan x u v + fan y u w + fan z v w

def gap (p q r s x y z u v w : V) :=
  4 * bondSum p q r s x y z u v w - spanSum p q r s x y z u v w

omit [InnerProductSpace ℝ V] in
theorem stress_compat (m p q r s x y z u v w : V) :
    HexagonStress.stress (p-m) (q-m) (r-m) (s-m) (x-m) (y-m) (z-m) (u-m) (v-m) (w-m) =
      gap p q r s x y z u v w := by
  simp only [HexagonStress.stress,sub_sub_sub_cancel_right,gap,bondSum,bridge,spanSum,fan]
  ring

def residual (m p q x : V) := (x-m) - ((p-m) + (q-m))

/-- The sharp individual bridge estimate of HexagonStress, translated
to the measured centroid. -/
theorem bridge_stability (p q r s x y z u v w : V) :
    16 * ‖residual (centroid p q r s) p q x‖^2 ≤ 5 * gap p q r s x y z u v w := by
  rw [← stress_compat (centroid p q r s)]
  exact HexagonStress.stability _ _ _ _ _ _ _ _ _ _ (centered p q r s)

def head (m p x y z : V) := (x-p) + (y-p) + (z-p) + (p-m)

def edgeSquares (m p q r s x y z u v w : V) :=
  ‖residual m p q x‖^2 + ‖residual m p r y‖^2 + ‖residual m p s z‖^2 +
  ‖residual m q r u‖^2 + ‖residual m q s v‖^2 + ‖residual m r s w‖^2

def headSquares (m p q r s x y z u v w : V) :=
  ‖head m p x y z‖^2 + ‖head m q x u v‖^2 + ‖head m r y u w‖^2 + ‖head m s z v w‖^2

private theorem corner (p q r s x y z : V) :
    ‖x + y + z - (p + p)‖^2 +
    ‖x - (p + q)‖^2 + ‖y - (p + r)‖^2 + ‖z - (p + s)‖^2 + 4 * ‖p‖^2 =
    3 * (‖x-p‖^2 + ‖y-p‖^2 + ‖z-p‖^2) +
    (‖x-q‖^2 + ‖y-r‖^2 + ‖z-s‖^2) - fan x y z +
    2 * ⟪p, p+q+r+s⟫_ℝ := by
  simp only [fan,norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_comm]
  ring

private theorem poles (p q r s : V) :
    ‖p-q‖^2 + ‖p-r‖^2 + ‖p-s‖^2 + ‖q-r‖^2 + ‖q-s‖^2 + ‖r-s‖^2 =
    4 * (‖p‖^2 + ‖q‖^2 + ‖r‖^2 + ‖s‖^2) - ‖p+q+r+s‖^2 := by
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left]
  ring

private theorem origin (p q r s x y z u v w : V) :
    2 * edgeSquares 0 p q r s x y z u v w + headSquares 0 p q r s x y z u v w =
    gap p q r s x y z u v w + ‖p+q+r+s‖^2 := by
  have h₁ := corner p q r s x y z
  have h₂ := corner q p r s x u v
  have h₃ := corner r p q s y u w
  have h₄ := corner s p q r z v w
  rw [show q+p+r+s = p+q+r+s by ac_rfl,add_comm q p] at h₂
  rw [show r+p+q+s = p+q+r+s by ac_rfl,add_comm r p,add_comm r q] at h₃
  rw [show s+p+q+r = p+q+r+s by ac_rfl,add_comm s p,add_comm s q,add_comm s r] at h₄
  have h : ⟪p,p+q+r+s⟫_ℝ + ⟪q,p+q+r+s⟫_ℝ + ⟪r,p+q+r+s⟫_ℝ + ⟪s,p+q+r+s⟫_ℝ =
      ‖p+q+r+s‖^2 := by rw [← inner_add_left,← inner_add_left,← inner_add_left,
        real_inner_self_eq_norm_sq]
  have he (a b c d : V) : head 0 a b c d = b+c+d-(a+a) := by unfold head; abel
  simp only [edgeSquares,residual,sub_zero,headSquares,he,gap,bondSum,bridge,spanSum]
  linarith only [h₁,h₂,h₃,h₄,h,poles p q r s]

theorem stress_at (m p q r s x y z u v w : V) :
    2 * edgeSquares m p q r s x y z u v w + headSquares m p q r s x y z u v w =
    gap p q r s x y z u v w + ‖(p-m)+(q-m)+(r-m)+(s-m)‖^2 := by
  simpa only [edgeSquares,residual,sub_zero,headSquares,head,gap,bondSum,bridge,spanSum,
    fan,sub_sub_sub_cancel_right] using
    origin (p-m) (q-m) (r-m) (s-m) (x-m) (y-m) (z-m) (u-m) (v-m) (w-m)

theorem stress (p q r s x y z u v w : V) :
    let m := centroid p q r s
    2 * edgeSquares m p q r s x y z u v w + headSquares m p q r s x y z u v w =
      gap p q r s x y z u v w := by
  dsimp only
  have hc := centered p q r s
  dsimp only at hc
  rw [stress_at,hc,norm_zero]
  ring

omit [InnerProductSpace ℝ V] in
theorem squares_nonneg (m p q r s x y z u v w : V) :
    0 ≤ edgeSquares m p q r s x y z u v w ∧ 0 ≤ headSquares m p q r s x y z u v w := by
  unfold edgeSquares headSquares
  constructor <;> positivity

theorem gap_nonneg (p q r s x y z u v w : V) : 0 ≤ gap p q r s x y z u v w := by
  obtain ⟨he,hh⟩ := squares_nonneg (centroid p q r s) p q r s x y z u v w
  linarith only [stress p q r s x y z u v w,he,hh]

assert_kernel_only centered
assert_kernel_only stress_compat
assert_kernel_only bridge_stability
assert_kernel_only stress_at
assert_kernel_only stress
assert_kernel_only gap_nonneg

end TetraStereo.Combinatorics.Universal.Choice.Adam
