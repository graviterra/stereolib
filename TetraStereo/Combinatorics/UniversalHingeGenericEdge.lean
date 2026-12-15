import TetraStereo.Combinatorics.UniversalHingeGenericLine

/-! # Skewness and nonorthogonality along the perturbation line -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type} [Fintype I]
open Polynomial

theorem nudge_skew (p : I → V) {i j k l : I} (ij : i ≠ j) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∀ᶠ t in cofinite, Skew (nudge p t i) (nudge p t j) (nudge p t k) (nudge p t l) := by
  let u := chordPoly p i j
  let v := chordPoly p i k
  let w := chordPoly p i l
  unfold Skew
  apply nonzero_cofinite _ (u 0 * (v 1 * w 2 - v 2 * w 1) +
    u 1 * (v 2 * w 0 - v 0 * w 2) + u 2 * (v 0 * w 1 - v 1 * w 0))
  · intro t
    simp only [u,v,w,det,eval_mul,eval_add,eval_sub,chordPoly_eval]
  simp only [nudge_one]
  exact moment_skew (rankLabel_ne ij) (rankLabel_ne ik) (rankLabel_ne il)
    (rankLabel_ne jk) (rankLabel_ne jl) (rankLabel_ne kl)

theorem nudge_dot (p : I → V) {i j k l : I} (ij : i ≠ j) (kl : k ≠ l) :
    ∀ᶠ t in cofinite, ⟪nudge p t j - nudge p t i,nudge p t l - nudge p t k⟫_ℝ ≠ 0 := by
  let u := chordPoly p i j
  let v := chordPoly p k l
  apply nonzero_cofinite _ (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)
  · intro t
    simp [u,v,chordPoly_eval,PiLp.inner_apply,Fin.sum_univ_succ]
    ring
  simp only [nudge_one]
  exact moment_dot (rankLabel_pos _) (rankLabel_pos _) (rankLabel_pos _) (rankLabel_pos _)
    (rankLabel_ne ij) (rankLabel_ne kl)

theorem nudge_good (p : I → V) {i j k l : I} (ij : i ≠ j) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∀ᶠ t in cofinite, Good (nudge p t i) (nudge p t j) (nudge p t k) (nudge p t l) :=
  (nudge_skew p ij ik il jk jl kl).and (nudge_dot p ij kl)

assert_kernel_only nudge_skew
assert_kernel_only nudge_dot
assert_kernel_only nudge_good
end
end TetraStereo.Combinatorics.Universal.Hinge
