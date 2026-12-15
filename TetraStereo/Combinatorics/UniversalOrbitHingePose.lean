import TetraStereo.Combinatorics.UniversalOrbitHinge

/-!
# An exact five-edge realization

The coordinates satisfy the same eight mixed constraints used by the
general decision procedure. In fact every pair of different vertices
has distance at least one.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

variable {x y z w : ℝ}

theorem equations (p : Fin 5 → V) :
    Realizes constraints p ↔ Function.Injective p ∧
      ‖p 1-p 0‖^2 = 1 ∧ ‖p 2-p 1‖^2 = 1 ∧ ‖p 2-p 3‖^2 = 1 ∧
      ‖p 3-p 4‖^2 = 1 ∧ ‖p 4-p 0‖^2 = 1 ∧
      ⟪p 1-p 0,p 4-p 0⟫_ℝ = 0 ∧ ⟪p 0-p 1,p 2-p 1⟫_ℝ = 0 ∧
      ⟪p 0-p 4,p 3-p 4⟫_ℝ = 0 := by
  have norm (v : V) : ‖v‖^2 = 1 ↔ ‖v‖ = 1 := by
    simpa using (sq_eq_sq₀ (norm_nonneg v) zero_le_one)
  simp [Realizes,constraints,Constraint.Holds,norm]

theorem normXYZ (v : V) : ‖v‖^2 = v 0^2 + v 1^2 + v 2^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

theorem dotXYZ (v u : V) : ⟪v,u⟫_ℝ = v 0*u 0 + v 1*u 1 + v 2*u 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem Valid.spaced (h : Valid x y z w) (i j : Fin 5) (ne : i ≠ j) :
    1 ≤ ‖pose x y z w i - pose x y z w j‖^2 := by
  suffices up : ∀ a b : Fin 5, a < b → 1 ≤ ‖pose x y z w a - pose x y z w b‖^2 by
    rcases lt_or_gt_of_ne ne with l|l
    · exact up i j l
    rw [norm_sub_rev]
    exact up j i l
  intro a b lt
  fin_cases a <;> fin_cases b <;> try omega
  all_goals simp [normXYZ,pose]
  all_goals linarith only [h.1,h.2.1,h.2.2,sq_nonneg (1-x),sq_nonneg (1-y),
    sq_nonneg z,sq_nonneg w]

theorem realize (h : Valid x y z w) : Realizes constraints (pose x y z w) := by
  rw [equations]
  constructor
  · intro i j same
    by_contra ne
    have g := h.spaced i j ne
    rw [same,sub_self,norm_zero] at g
    norm_num at g
  simp [pose,normXYZ,dotXYZ]
  repeat' apply And.intro
  all_goals linarith only [h.1,h.2.1,h.2.2]

variable {T : Type} [TopologicalSpace T] {a b c d : T → ℝ}

theorem continuous_pose (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => pose (a t) (b t) (c t) (d t)) := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    first | exact continuous_const | exact ha | exact hb | exact hc | exact hd

theorem continuous_encode_pose (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => encode (pose (a t) (b t) (c t) (d t))) := by
  apply continuous_pi
  rintro ⟨i,j⟩
  exact (PiLp.continuous_apply 2 _ j).comp
    ((continuous_apply i).comp (continuous_pose ha hb hc hd))

assert_kernel_only equations
assert_kernel_only Valid.spaced
assert_kernel_only realize
assert_kernel_only continuous_pose
assert_kernel_only continuous_encode_pose
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
