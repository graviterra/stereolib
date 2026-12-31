import TetraStereo.OneCenter.LocalizedRule3Spatial
import TetraStereo.Combinatorics.UniversalStereoDecide

/-!
# Recovering the exact planar alkene predicate

For any selected quartet of rational points the exact rational Rule 3 test
agrees with the real planar alkene predicate. The Gram identity gives an
alternative recovery test when lengths and bend products are known.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingAlkenePlanarity

open OneCenter
open TetraStereo.Combinatorics.Universal TetraStereo.Combinatorics.UniversalStereo
open TetraStereo.Combinatorics.UniversalCarbon TetraStereo.Combinatorics.HexagonStrip
open scoped InnerProductSpace

variable {I : Type}

def scalar (p : I → CartesianPoint3) (j : Coord I) : ℚ :=
  ![(p j.1).x, (p j.1).y, (p j.1).z] j.2

noncomputable def placement (p : I → CartesianPoint3) :=
  decode (fun j => (scalar p j : ℝ))

def tag : Geometry → OfficialRule3Geometry
  | .Z => .seqcis
  | .E => .seqtrans

/-- The two exact tests agree on arbitrary supplied reference atoms, including
degenerate inputs. This makes no claim about the choice of priority ligands. -/
theorem strict_iff (p : I → CartesianPoint3) (l a b r : I) (g : Geometry) :
    Constraint.Holds (placement p) (.alkene l a b r g) ↔
      rule3GeometryOfSpatialReferences? (p a) (p b) (p l) (p r) = some (tag g) := by
  have bridge : ((Constraint.alkene l a b r g).compile position).check (scalar p) = true ↔
      Constraint.Holds (placement p) (.alkene l a b r g) :=
    (Formula.check_iff _ _).trans (Constraint.compile_iff position (fun j => ↑(scalar p j)) _)
  rw [← bridge, rule3GeometryOfSpatialReferences?_eq_some_iff]
  cases g <;> simp only [Constraint.compile, alkeneTest, Geometry.sense, Sense.test,
    Formula.check, Bool.and_eq_true, decide_eq_true_eq] <;> rfl

/-- Once the appropriate strict sign is given, the remaining test is exactly
one zero test, independent of the magnitude or sign of a nonzero twist. -/
theorem given_sign (p : I → CartesianPoint3) (l a b r : I) (g : Geometry)
    (sign : match g with
      | .Z => 0 < CartesianPoint3.rule3SideProduct (p a) (p b) (p l) (p r)
      | .E => CartesianPoint3.rule3SideProduct (p a) (p b) (p l) (p r) < 0) :
    Constraint.Holds (placement p) (.alkene l a b r g) ↔
      CartesianPoint3.rule3Coplanarity (p a) (p b) (p l) (p r) = 0 := by
  rw [strict_iff, rule3GeometryOfSpatialReferences?_eq_some_iff]
  cases g <;> exact ⟨fun h => h.1, fun h => ⟨h, sign⟩⟩

/-- The amount by which the squared side product misses equality is exactly
the squared triple product times the squared axis length. -/
theorem normal_area (u v w : V) :
    ‖u‖^2 * det u v w ^ 2 + ⟪cp u v,cp u w⟫_ℝ ^ 2 =
      (‖u‖^2 * ‖v‖^2 - ⟪u,v⟫_ℝ ^ 2) * (‖u‖^2 * ‖w‖^2 - ⟪u,w⟫_ℝ ^ 2) := by
  have dot (x : V) : ⟪cp u v,x⟫_ℝ = det u v x := by
    simp [cp, det, PiLp.inner_apply, Fin.sum_univ_succ]
    ring
  have orth : ⟪cp u v,u⟫_ℝ = 0 := by
    rw [dot]
    unfold det
    ring
  have cross : cp (cp u v) (cp u w) = det u v w • u := by
    rw [triple_cp, orth, dot, zero_smul, sub_zero]
  have identity := cp_norm (cp u v) (cp u w)
  rw [cross, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm (det u v w ^ 2)] at identity
  rw [← cp_norm u v, ← cp_norm u w, add_sub_cancel_right, add_sub_cancel_right]
  exact identity

/-- A magnitude-sensitive criterion also valid at a collapsed axis. -/
theorem gram_iff (g : Geometry) (u v w : V) :
    Alkene g u v w ↔
      ⟪cp u v,cp u w⟫_ℝ ^ 2 =
        (‖u‖^2 * ‖v‖^2 - ⟪u,v⟫_ℝ ^ 2) * (‖u‖^2 * ‖w‖^2 - ⟪u,w⟫_ℝ ^ 2) ∧
      g.sense.accepts ⟪cp u v,cp u w⟫_ℝ := by
  rw [alkene_iff, ← normal_area]
  apply and_congr_left'
  constructor
  · intro h
    rw [h]
    ring
  intro h
  have z : ‖u‖^2 * det u v w ^ 2 = 0 := by linarith only [h]
  rcases mul_eq_zero.mp z with hu | hd
  · have e := norm_eq_zero.mp (sq_eq_zero_iff.mp hu)
    simp [e, det]
  exact sq_eq_zero_iff.mp hd

/-- Fixing the two bends as scalar products in addition to the three lengths
restores the missing test if the full signed product has been kept. -/
theorem fixed_bends (g : Geometry) {u v w u' v' w' : V}
    (axis : ‖u‖ = ‖u'‖) (left : ‖v‖ = ‖v'‖) (right : ‖w‖ = ‖w'‖)
    (atLeft : ⟪u,v⟫_ℝ = ⟪u',v'⟫_ℝ) (atRight : ⟪u,w⟫_ℝ = ⟪u',w'⟫_ℝ)
    (signed : ⟪cp u v,cp u w⟫_ℝ = ⟪cp u' v',cp u' w'⟫_ℝ) :
    Alkene g u v w ↔ Alkene g u' v' w' := by
  rw [gram_iff, gram_iff, axis, left, right, atLeft, atRight, signed]

assert_kernel_only strict_iff
assert_kernel_only given_sign
assert_kernel_only normal_area
assert_kernel_only gram_iff
assert_kernel_only fixed_bends

end TetraStereo.Engine.RingAlkenePlanarity
