import TetraStereo.Combinatorics.UniversalFlipLiftFaceArea

/-!
# A moving tip expressed in a triangular frame

Pair the mixed Gram identity with each Cartesian coordinate vector.
Solving for the corresponding tip coordinate gives a formula in the
two moving edges and five original scalar products, together with the
signed volume. The denominator is the base Gram determinant.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

open HexagonStrip HexagonOrbit UniversalStereo.Shape
open scoped InnerProductSpace

noncomputable section

def offsetTip (u v w x y : V) : V :=
  WithLp.toLp 2 fun k =>
    (det u v w * det x y (EuclideanSpace.single k 1) +
      x k * (‖v‖^2 * ⟪w,u⟫_ℝ - ⟪u,v⟫_ℝ * ⟪w,v⟫_ℝ) +
      y k * (‖u‖^2 * ⟪w,v⟫_ℝ - ⟪u,v⟫_ℝ * ⟪w,u⟫_ℝ)) /
      (‖u‖^2 * ‖v‖^2 - ⟪u,v⟫_ℝ^2)

theorem offsetTip_eq (R : Motion) (proper : Direct R) (u v w : V)
    (h : 0 < ‖u‖^2 * ‖v‖^2 - ⟪u,v⟫_ℝ^2) :
    offsetTip u v w (R u) (R v) = R w := by
  ext k
  have e := mixed_gram (R u) (R v) (R w) (R u) (R v) (EuclideanSpace.single k 1)
  simp only [proper u v w,LinearIsometryEquiv.inner_map_map,EuclideanSpace.inner_single_right,
    starRingEnd_apply,star_trivial,one_mul,real_inner_self_eq_norm_sq,real_inner_comm u v] at e
  simp only [offsetTip,WithLp.ofLp_toLp]
  apply (div_eq_iff h.ne').mpr
  linear_combination e

theorem offsetTip_cont {T : Type} [TopologicalSpace T] {u v w x y : T → V}
    (cu : Continuous u) (cv : Continuous v) (cw : Continuous w)
    (cx : Continuous x) (cy : Continuous y)
    (a : ∀ t, 0 < ‖u t‖^2 * ‖v t‖^2 - ⟪u t,v t⟫_ℝ^2) :
    Continuous (fun t => offsetTip (u t) (v t) (w t) (x t) (y t)) := by
  unfold offsetTip
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro k
  refine Continuous.div ?_ ?_ (fun t => (a t).ne')
  · unfold det; fun_prop
  · fun_prop

assert_kernel_only offsetTip_eq
assert_kernel_only offsetTip_cont

end
end TetraStereo.Combinatorics.Universal.Flip
