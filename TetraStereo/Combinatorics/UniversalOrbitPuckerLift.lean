import TetraStereo.Combinatorics.UniversalOrbitPuckerCut

/-! # Lifting a direction of the half-angle plane to either laboratory position -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set

open HexagonStrip HexagonCage UniversalStereo Mirror
namespace Cut

def shift (a : ℝ) (x : Axes) : Axes := fun i => x i + a
def lift (a : ℝ) (p : Ray) := shift a (place (hinge (stretch 1 p)))

theorem same (x : Axes) (a : ℝ) : Proper (decode x) (decode (shift a x)) := by
  refine ⟨LinearIsometryEquiv.refl ℝ V,!₂[a,a,a],fun _ _ _ => rfl,fun i => ?_⟩
  ext j
  fin_cases j <;> rfl

theorem same_class (a b : ℝ) (p : Ray) :
    orbit labelled false (lift a p) = orbit labelled false (lift b p) :=
  (proper_orbit (same _ a)).symm.trans (proper_orbit (same _ b))

theorem shift_height (x : Axes) (a : ℝ) (i : Fin 5) :
    height (shift a x) i = height x i := (((sameShape_iff 0 _ _).mpr (same x a)).2 1 4 i).symm

theorem readings_lift (a : ℝ) (p : Ray) :
    lift a p (0,0) = a ∧ height (lift a p) 2 = (arm (factor 1 p * p.2)).2 ∧
    height (lift a p) 3 = (arm (factor 1 p * p.1)).2 := by
  rw [lift,shift_height,shift_height]
  constructor
  · change (0 : ℝ) + a = a
    exact zero_add _
  simp [height,place,decode_encode,hinge,stretch,volumeAt,pose,det]

theorem lift_mem (a : ℝ) {p : Ray} (hp : p ≠ 0) (hwa : 0 ≤ p.1)
    (side : a = 0 ∧ 0 ≤ p.2 ∨ a = 1 ∧ p.2 ≤ 0) : lift a p ∈ C := by
  apply inside
  rw [mem]
  have ht := stretch_mem (by norm_num : (0:ℝ) < 1) (by norm_num) hp
  have hf := factor_pos (by norm_num : (0:ℝ) < 1) (by norm_num) hp
  obtain ⟨o,z,w⟩ := readings_lift a p
  rw [o,z,w]
  refine ⟨(in_space _).mpr ((Plane.proper_realizes (same _ a) constraints).mp
    ((in_space _).mp (place_mem ((hinge_iff _ _).mpr ht)))),?_,?_⟩
  · simp only [arm]
    positivity
  rcases side with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact .inl ⟨rfl,by simp only [arm]; positivity⟩
  exact .inr ⟨rfl,div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos hf.le h))
    (by positivity)⟩

def roll (v : V) : V := !₂[-v 0,-v 1,v 2]

def rotate : V ≃ₗᵢ[ℝ] V where
  toFun := roll
  invFun := roll
  left_inv v := by ext i; fin_cases i <;> simp [roll]
  right_inv v := by ext i; fin_cases i <;> simp [roll]
  map_add' v w := by ext i; fin_cases i <;> simp [roll,add_comm]
  map_smul' s v := by ext i; fin_cases i <;> simp [roll]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [normXYZ,roll]

theorem reverse_frame (q : Frame) :
    Proper (decode (place (mirror q))) (-decode (place q)) := by
  refine ⟨rotate,0,?_,fun i => ?_⟩
  · intro u v w
    change det (roll u) (roll v) (roll w) = _
    simp [det,roll]
    ring
  rw [place,place,decode_encode,decode_encode,add_zero]
  change roll _ = -_
  ext j
  fin_cases i <;> fin_cases j <;> simp [roll,pose,mirror]

theorem opposite_class (a b : ℝ) (p : Ray) :
    orbit labelled false (lift a (-p)) = orbit labelled false (-(lift b p)) := by
  unfold lift
  rw [stretch_neg,hinge_neg]
  have mid : orbit labelled false (place (mirror (hinge (stretch 1 p)))) =
      orbit labelled false (-(place (hinge (stretch 1 p)))) := proper_orbit (reverse_frame _)
  exact ((proper_orbit (same _ a)).symm.trans mid).trans (orbit_neg (proper_orbit (same _ b)))

assert_kernel_only same
assert_kernel_only same_class
assert_kernel_only shift_height
assert_kernel_only readings_lift
assert_kernel_only lift_mem
assert_kernel_only reverse_frame
assert_kernel_only opposite_class
end Cut
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
