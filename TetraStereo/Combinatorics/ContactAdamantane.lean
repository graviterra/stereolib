import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-!
# Rigidity of the once-subdivided tetrahedron

Translate all ten sites by the same vector so that the four original
vertices have centroid zero. Only the twelve bond upper bounds and the
eighteen two-step lower bounds are imposed. No lattice, torsion or
ambient dimension is assumed.
-/

namespace TetraStereo.Combinatorics.ContactAdamantane

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The two bonds on p—x—q and the distance across the angle at x. -/
structure Bridge (p q x : V) : Prop where
  near : ‖x - p‖ ^ 2 ≤ 1
  far : ‖x - q‖ ^ 2 ≤ 1
  span : (8 : ℝ) / 3 ≤ ‖p - q‖ ^ 2

omit [InnerProductSpace ℝ V] in
theorem Bridge.flip {p q x : V} (h : Bridge p q x) : Bridge q p x :=
  ⟨h.far, h.near, by rw [norm_sub_rev]; exact h.span⟩

/-- The three distances across the angles at an original vertex. -/
structure Fan (x y z : V) : Prop where
  xy : (8 : ℝ) / 3 ≤ ‖x - y‖ ^ 2
  xz : (8 : ℝ) / 3 ≤ ‖x - z‖ ^ 2
  yz : (8 : ℝ) / 3 ≤ ‖y - z‖ ^ 2

/-- Incidences at a single corner. The exact identity holds for arbitrary
sites even when none of the length bounds are satisfied. -/
theorem corner_identity (p q r s x y z : V) (center : p + q + r + s = 0) :
    ‖(x + y + z) - (p + p)‖ ^ 2 +
    ‖x - (p + q)‖ ^ 2 + ‖y - (p + r)‖ ^ 2 + ‖z - (p + s)‖ ^ 2 + 4 * ‖p‖ ^ 2 =
    3 * (‖x - p‖ ^ 2 + ‖y - p‖ ^ 2 + ‖z - p‖ ^ 2) +
    (‖x - q‖ ^ 2 + ‖y - r‖ ^ 2 + ‖z - s‖ ^ 2) -
    (‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) := by
  have h : ⟪p, p + q + r + s⟫_ℝ = 0 := by rw [center, inner_zero_right]
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_comm] at h ⊢
  linarith only [h]

/-- The sum of the six squared distances across bridge sites. -/
theorem opposite_sum (p q r s : V) (center : p + q + r + s = 0) :
    ‖p - q‖ ^ 2 + ‖p - r‖ ^ 2 + ‖p - s‖ ^ 2 +
    ‖q - r‖ ^ 2 + ‖q - s‖ ^ 2 + ‖r - s‖ ^ 2 =
    4 * (‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖r‖ ^ 2 + ‖s‖ ^ 2) := by
  have h : ‖p + q + r + s‖ ^ 2 = 0 := by simp [center]
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left] at h ⊢
  linarith only [h]

theorem corner_bound {p q r s x y z : V}
    (center : p + q + r + s = 0) (hx : Bridge p q x)
    (hy : Bridge p r y) (hz : Bridge p s z) (h : Fan x y z) :
    ‖p‖ ^ 2 ≤ 1 ∧ (‖p‖ ^ 2 = 1 → x = p + q ∧ y = p + r ∧ z = p + s) := by
  have b : ‖x - (p + q)‖ ^ 2 + ‖y - (p + r)‖ ^ 2 + ‖z - (p + s)‖ ^ 2 +
      4 * ‖p‖ ^ 2 ≤ 4 := by
    linarith only [corner_identity p q r s x y z center,
      sq_nonneg ‖(x + y + z) - (p + p)‖, hx.near, hx.far, hy.near, hy.far,
      hz.near, hz.far, h.xy, h.xz, h.yz]
  have nx := sq_nonneg ‖x - (p + q)‖
  have ny := sq_nonneg ‖y - (p + r)‖
  have nz := sq_nonneg ‖z - (p + s)‖
  refine ⟨by linarith only [b, nx, ny, nz], ?_⟩
  intro hp
  refine ⟨?_, ?_, ?_⟩ <;>
    apply sub_eq_zero.mp <;> apply norm_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
    linarith only [hp, b, nx, ny, nz]

/-- All six bridge positions are forced, and the original vertices are
the vertices of a regular tetrahedron on the unit sphere. -/
theorem rigid_cell (p q r s x y z u v w : V) (center : p + q + r + s = 0)
    (hx : Bridge p q x) (hy : Bridge p r y) (hz : Bridge p s z)
    (hu : Bridge q r u) (hv : Bridge q s v) (hw : Bridge r s w)
    (fp : Fan x y z) (fq : Fan x u v) (fr : Fan y u w) (fs : Fan z v w) :
    x = p + q ∧ y = p + r ∧ z = p + s ∧ u = q + r ∧ v = q + s ∧ w = r + s ∧
    ‖p‖ ^ 2 = 1 ∧ ‖q‖ ^ 2 = 1 ∧ ‖r‖ ^ 2 = 1 ∧ ‖s‖ ^ 2 = 1 ∧
    ‖p - q‖ ^ 2 = 8 / 3 ∧ ‖p - r‖ ^ 2 = 8 / 3 ∧ ‖p - s‖ ^ 2 = 8 / 3 ∧
    ‖q - r‖ ^ 2 = 8 / 3 ∧ ‖q - s‖ ^ 2 = 8 / 3 ∧ ‖r - s‖ ^ 2 = 8 / 3 := by
  have ep := corner_bound center hx hy hz fp
  have eq := corner_bound ((show q + p + r + s = p + q + r + s by ac_rfl).trans center)
    hx.flip hu hv fq
  have er := corner_bound ((show r + p + q + s = p + q + r + s by ac_rfl).trans center)
    hy.flip hu.flip hw fr
  have es := corner_bound ((show s + p + q + r = p + q + r + s by ac_rfl).trans center)
    hz.flip hv.flip hw.flip fs
  have total := opposite_sum p q r s center
  have exactSum : ‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖r‖ ^ 2 + ‖s‖ ^ 2 = 4 := by
    linarith only [ep.1, eq.1, er.1, es.1, total, hx.span, hy.span, hz.span,
      hu.span, hv.span, hw.span]
  have poles : ‖p‖ ^ 2 = 1 ∧ ‖q‖ ^ 2 = 1 ∧ ‖r‖ ^ 2 = 1 ∧ ‖s‖ ^ 2 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ep.1, eq.1, er.1, es.1, exactSum]
  obtain ⟨px, py, pz⟩ := ep.2 poles.1
  obtain ⟨_, qu, qv⟩ := eq.2 poles.2.1
  obtain ⟨_, _, rw'⟩ := er.2 poles.2.2.1
  refine ⟨px, py, pz, qu, qv, rw', poles.1, poles.2.1, poles.2.2.1, poles.2.2.2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [total, exactSum, hx.span, hy.span, hz.span, hu.span, hv.span, hw.span]

assert_kernel_only corner_identity
assert_kernel_only opposite_sum
assert_kernel_only corner_bound
assert_kernel_only rigid_cell

end TetraStereo.Combinatorics.ContactAdamantane
