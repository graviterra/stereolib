import TetraStereo.Combinatorics.UniversalSpinMirrorInverse

/-!
# The entire region bounded by the repeated-edge cusp

Any point satisfying the discriminant inequality has a centered triple.
The interval 0 ≤ m ≤ 1 gives noncoplanar Euclidean realizations for all
of them. Here e sets the scale through mag e. These geometric results
do not assign a spin spectrum to a scalene tetrahedron.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.MirrorVolume
open Universal.Flip

/-- The cubic on the middle interval supplies one root. Its two remaining
roots come from a quadratic with nonnegative discriminant, including at m = 0. -/
theorem centered_exists {m c : ℝ} (hm : 0 ≤ m) (hc : c^2 ≤ m^3) :
    ∃ x y z : ℝ, x+y+z = 0 ∧ 2*(x^2+y^2+z^2) = 3*m ∧ -4*x*y*z = c := by
  let s := Real.sqrt m
  have s0 : 0 ≤ s := Real.sqrt_nonneg m
  have hs : s^2 = m := Real.sq_sqrt hm
  have le : c^2 ≤ (m*s)^2 := by
    rw [mul_pow, hs, ← pow_succ]
    exact hc
  have bound := sq_le_sq.mp le
  rw [abs_of_nonneg (mul_nonneg hm s0), abs_le] at bound
  let f := fun z : ℝ => z*(3*m - 4*z^2)
  have cont : Continuous f := by unfold f; fun_prop
  have range : c ∈ Set.Icc (f (-s/2)) (f (s/2)) := by
    unfold f
    constructor <;> linarith [congrArg (fun a => s*a) hs, bound.1, bound.2]
  obtain ⟨z, ⟨lo, hi⟩, hz⟩ := intermediate_value_Icc (by linarith : -s/2 ≤ s/2)
    cont.continuousOn range
  have nonneg : 0 ≤ 3*(m-z^2) := by
    linarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  let d := Real.sqrt (3*(m-z^2))
  have hd : d^2 = 3*(m-z^2) := Real.sq_sqrt nonneg
  refine ⟨(-z+d)/2, (-z-d)/2, z, by ring, ?_, ?_⟩
  · linarith only [hd]
  · unfold f at hz
    linarith only [hz, congrArg (fun a => z*a) hd]

theorem circle_spatial {m x y z : ℝ} (h : x+y+z = 0)
    (hm : 2*(x^2+y^2+z^2) = 3*m) (h1 : m ≤ 1) :
    Spatial (3*m+1+x) (3*m+1+y) (3*m+1+z) 6 := by
  have h0 : 0 ≤ m := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have eq : areaSq (3*m+1+x) (3*m+1+y) (3*m+1+z) = 3*((3*m+1)^2-m)/16 := by
    unfold areaSq
    rw [show z = -x-y by linarith] at hm ⊢
    linarith
  have le : (-4*x*y*z)^2 ≤ 1 := (circle_bound h hm).trans (pow_le_one₀ h0 h1)
  have lb : -1 ≤ -4*x*y*z := by linarith [sq_nonneg (-4*x*y*z+1)]
  rw [spatial_iff, eq, centered_volume h hm]
  refine ⟨?_, ?_, ?_⟩
  · linarith [sq_nonneg (x+1/4), sq_nonneg y, sq_nonneg z]
  · linarith [sq_nonneg m]
  · linarith [sq_nonneg m, mul_le_mul_of_nonneg_left h1 (sq_nonneg m)]

def CircleRealizes (e v : ℝ) : Prop :=
  mag e ≤ 1 ∧ ∃ x y z : ℝ, x+y+z = 0 ∧ 2*(x^2+y^2+z^2) = 3*mag e ∧
    ∃ p : Pose, lengths p = tetra (3*mag e+1+x) (3*mag e+1+y) (3*mag e+1+z) 6 ∧
      orient p ≠ 0 ∧ poseVolumeSq p = v

/-- The full closed region, including the origin and both boundary arcs. -/
theorem filled_iff (e v : ℝ) :
    CircleRealizes e v ↔ 0 ≤ mag e ∧ mag e ≤ 1 ∧ (score e v)^2 ≤ (mag e)^3 := by
  constructor
  · rintro ⟨hi, x, y, z, h, hm, p, hp, _, rfl⟩
    have hs := circle_score h hm
    dsimp only at hs
    rw [pose_volume hp, hs]
    exact ⟨by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z], hi, circle_bound h hm⟩
  · rintro ⟨lo, hi, hc⟩
    obtain ⟨x, y, z, h, hm, hs⟩ := centered_exists lo hc
    obtain ⟨p, hp, np⟩ := circle_spatial h hm hi
    refine ⟨hi, x, y, z, h, hm, p, hp, np, ?_⟩
    rw [pose_volume hp]
    have eq := (circle_score h hm).trans hs
    unfold score at eq
    linarith

assert_kernel_only centered_exists
assert_kernel_only circle_spatial
assert_kernel_only filled_iff

end TetraStereo.Combinatorics.SpinReturn.MirrorVolume
