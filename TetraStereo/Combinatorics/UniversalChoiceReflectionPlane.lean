import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Three-dimensional identity for the perpendicular bisector plane

If the vectors u, v, z are perpendicular to a common nonzero w, the
Gram determinant times z has a division-free expansion along u, v.
This also holds for collinear u, v where it reduces to 0 = 0.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open HexagonStrip
open scoped InnerProductSpace

open scoped Matrix

private theorem plane_coords (u v z w : Fin 3 → ℝ) (hw : w ≠ 0)
    (hu : u ⬝ᵥ w = 0) (hv : v ⬝ᵥ w = 0) (hz : z ⬝ᵥ w = 0) :
    ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v)^2) • z =
      ((v ⬝ᵥ v) * (u ⬝ᵥ z) - (u ⬝ᵥ v) * (v ⬝ᵥ z)) • u +
      ((u ⬝ᵥ u) * (v ⬝ᵥ z) - (u ⬝ᵥ v) * (u ⬝ᵥ z)) • v := by
  have cw : (u ⨯₃ v) ⨯₃ w = 0 := by
    rw [cross_cross_eq_smul_sub_smul,hu,hv,zero_smul,zero_smul,sub_zero]
  have nz : (u ⨯₃ v) ⬝ᵥ z = 0 := by
    have eq := cross_cross_eq_smul_sub_smul' z (u ⨯₃ v) w
    rw [cw,map_zero,hz,zero_smul,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at eq
    exact (smul_eq_zero.mp eq).resolve_right hw
  have proj := cross_cross_eq_smul_sub_smul' (u ⨯₃ v) (u ⨯₃ v) z
  rw [nz,zero_smul,zero_sub,cross_dot_cross,cross_cross_eq_smul_sub_smul u v z,
    map_sub,map_smul,map_smul,cross_cross_eq_smul_sub_smul,cross_cross_eq_smul_sub_smul,
    dotProduct_comm v u] at proj
  rw [pow_two,← neg_inj,← proj]
  module

private theorem ofLp_dot (u v : V) :
    u.ofLp ⬝ᵥ v.ofLp = ⟪u,v⟫_ℝ := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

theorem plane_sum (u v z w : V) (hw : w ≠ 0)
    (hu : ⟪u,w⟫_ℝ = 0) (hv : ⟪v,w⟫_ℝ = 0) (hz : ⟪z,w⟫_ℝ = 0) :
    (‖u‖^2 * ‖v‖^2 - ⟪u,v⟫_ℝ^2) • z =
      (‖v‖^2 * ⟪u,z⟫_ℝ - ⟪u,v⟫_ℝ * ⟪v,z⟫_ℝ) • u +
      (‖u‖^2 * ⟪v,z⟫_ℝ - ⟪u,v⟫_ℝ * ⟪u,z⟫_ℝ) • v := by
  have p := plane_coords u.ofLp v.ofLp z.ofLp w.ofLp
    (fun h => hw ((WithLp.ofLp_eq_zero 2).mp h)) (by rw [ofLp_dot,hu])
    (by rw [ofLp_dot,hv]) (by rw [ofLp_dot,hz])
  apply WithLp.ofLp_injective 2
  simp only [ofLp_dot,real_inner_self_eq_norm_sq] at p
  exact p

assert_kernel_only plane_sum

end TetraStereo.Combinatorics.Universal.Choice
