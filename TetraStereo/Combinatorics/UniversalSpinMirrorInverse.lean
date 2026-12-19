import TetraStereo.Combinatorics.UniversalSpinMirrorCusp

/-!
# Recovering the three squared base lengths on a whole circle

Fix their sum and sum of squares, and the common squared distance to the
fourth point. Squared volume then supplies the last coefficient of a
monic cubic whose roots recover the base lengths with multiplicity.
This identifies an unordered triple. It does not choose a handedness or
assign lengths to labelled edges. The pose theorems use Euclidean realizations.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.MirrorVolume
open Universal.Flip

/-- Inputs are sum, sum of squares, squared fourth distance and squared volume. -/
def inverseCubic (s q r d t : ℝ) : ℝ :=
  t^3 - s*t^2 + (s^2 - q)*t/2 - (r*(s^2 - 2*q) - 144*d)

theorem inverse_factor (u v w r t : ℝ) :
    inverseCubic (u+v+w) (u^2+v^2+w^2) r (volumeSq u v w r) t =
      (t-u)*(t-v)*(t-w) := by
  unfold inverseCubic volumeSq areaSq
  ring

private theorem pair_perm (v w V W : ℝ) (hs : v+w = V+W) (hq : v^2+w^2 = V^2+W^2) :
    List.Perm [v,w] [V,W] := by
  have h : (v-V)*(v-W) = 0 := by
    rw [show w = V+W-v by linarith] at hq
    linarith
  rcases mul_eq_zero.mp h with e|e
  · rw [sub_eq_zero.mp e, show w = W by linarith]
  · rw [sub_eq_zero.mp e, show w = V by linarith]
    exact List.Perm.swap _ _ []

variable {u v w U V W : ℝ}

theorem circle_area (hs : u+v+w = U+V+W) (hq : u^2+v^2+w^2 = U^2+V^2+W^2) :
    areaSq u v w = areaSq U V W := by
  unfold areaSq
  linarith [congrArg (fun t : ℝ => t^2) hs]

/-- No positivity, distinctness or division by an edge is required. -/
theorem circle_iff (r : ℝ) (hs : u+v+w = U+V+W) (hq : u^2+v^2+w^2 = U^2+V^2+W^2) :
    volumeSq u v w r = volumeSq U V W r ↔ List.Perm [u,v,w] [U,V,W] := by
  constructor
  · intro he
    have root := inverse_factor u v w r u
    rw [hs, hq, he, inverse_factor, sub_self, zero_mul, zero_mul] at root
    rcases mul_eq_zero.mp root with huv|hw
    · rcases mul_eq_zero.mp huv with hu|hv
      · rw [sub_eq_zero.mp hu] at hs hq ⊢
        exact List.Perm.cons U (pair_perm v w V W (by linarith) (by linarith))
      · rw [sub_eq_zero.mp hv] at hs hq ⊢
        exact (List.Perm.cons V (pair_perm v w U W (by linarith) (by linarith))).trans
          (List.Perm.swap _ _ [W])
    · rw [sub_eq_zero.mp hw] at hs hq ⊢
      exact (List.Perm.cons W (pair_perm v w V U (by linarith) (by linarith))).trans
        (List.reverse_perm [U,V,W])
  · intro hp
    have he := hp.prod_eq
    simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at he
    rw [volumeSq, volumeSq, circle_area hs hq, he]

theorem centered_iff (a r : ℝ) {x y z X Y Z : ℝ}
    (h : x+y+z = 0) (H : X+Y+Z = 0) (hq : x^2+y^2+z^2 = X^2+Y^2+Z^2) :
    volumeSq (a+x) (a+y) (a+z) r = volumeSq (a+X) (a+Y) (a+Z) r ↔
      List.Perm [a+x,a+y,a+z] [a+X,a+Y,a+Z] := by
  apply circle_iff
  · linarith
  · linarith [congrArg (fun t : ℝ => a*t) (h.trans H.symm)]

theorem pose_circle_iff {p q : Pose} {r : ℝ} (hp : lengths p = tetra u v w r)
    (hq : lengths q = tetra U V W r) (hs : u+v+w = U+V+W)
    (h2 : u^2+v^2+w^2 = U^2+V^2+W^2) :
    poseVolumeSq p = poseVolumeSq q ↔ List.Perm [u,v,w] [U,V,W] := by
  rw [pose_volume hp, pose_volume hq, circle_iff r hs h2]

section Centered
variable {x y z m : ℝ} (h : x+y+z = 0) (hm : 2*(x^2+y^2+z^2) = 3*m)

include h hm

theorem centered_volume (a r : ℝ) :
    volumeSq (a+x) (a+y) (a+z) r = (3*r*(a^2-m) - a^3 + 3*a*m/4 - x*y*z)/144 := by
  rw [show m = 2*(x^2+y^2+z^2)/3 by linarith, show z = -x-y by linarith]
  unfold volumeSq areaSq
  ring

/-- Discriminant of the cubic with roots the three centered lengths. -/
theorem circle_discriminant :
    m^3 - (-4*x*y*z)^2 = 16/27*(x-y)^2*(y-z)^2*(z-x)^2 := by
  rw [show m = 2*(x^2+y^2+z^2)/3 by linarith, show z = -x-y by linarith]
  ring

theorem circle_bound : (-4*x*y*z)^2 ≤ m^3 := by
  rw [← sub_nonneg, circle_discriminant h hm]
  positivity

theorem circle_boundary : (-4*x*y*z)^2 = m^3 ↔ x = y ∨ y = z ∨ z = x := by
  rw [eq_comm, ← sub_eq_zero, circle_discriminant h hm]
  norm_num [mul_eq_zero, sub_eq_zero, or_assoc]

end Centered

/-- At the scale used for the four-site family, the volume score is a
signed product for any triple on the circle. No spin spectrum for a
scalene base is presumed by this algebraic statement. -/
theorem circle_score {e x y z : ℝ} (h : x+y+z = 0)
    (hm : 2*(x^2+y^2+z^2) = 3*mag e) :
    let a := 3*mag e + 1
    score e (volumeSq (a+x) (a+y) (a+z) 6) = -4*x*y*z := by
  dsimp only
  rw [centered_volume h hm]
  unfold score baseline mag
  ring

/-- The old cusp equation picks out precisely the repeated-edge triples. -/
theorem pose_boundary {e x y z : ℝ} {p : Pose} (h : x+y+z = 0)
    (hm : 2*(x^2+y^2+z^2) = 3*mag e)
    (hp : lengths p = tetra (3*mag e + 1+x) (3*mag e + 1+y) (3*mag e + 1+z) 6) :
    (score e (poseVolumeSq p))^2 = (mag e)^3 ↔ x = y ∨ y = z ∨ z = x := by
  have sc := circle_score h hm
  dsimp only at sc
  rw [pose_volume hp, sc, circle_boundary h hm]

assert_kernel_only centered_volume
assert_kernel_only circle_discriminant
assert_kernel_only circle_bound
assert_kernel_only circle_boundary
assert_kernel_only circle_score
assert_kernel_only pose_boundary
assert_kernel_only inverse_factor
assert_kernel_only circle_area
assert_kernel_only circle_iff
assert_kernel_only centered_iff
assert_kernel_only pose_circle_iff

end TetraStereo.Combinatorics.SpinReturn.MirrorVolume
