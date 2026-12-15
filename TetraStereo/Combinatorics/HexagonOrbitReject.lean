import TetraStereo.Combinatorics.HexagonOrbitGrid

/-!
# Negative certificates in three dimensions

For each of the forty rejected words an explicit equality exhibits
coincident middle sites, a crossing between rungs at a tenth of a bond,
or a crossing between rails at five and six elevenths of a bond.
-/

namespace TetraStereo.Combinatorics.HexagonOrbit

open TetraStereo.Combinatorics.HexagonStrip
open TetraStereo.Combinatorics.HexagonEnumeration

private def blend (s : ℤ) (a : Grid) (t : ℤ) (b : Grid) : Grid :=
  (s*a.1+t*b.1, s*a.2.1+t*b.2.1, s*a.2.2+t*b.2.2)

private def obstruction (m : ℕ) : Prop :=
  let f := raw m
  f 0 1 = f 4 1 ∨ f 1 1 = f 5 1 ∨ f 2 1 = f 6 1 ∨
  blend 9 (f 0 0) 1 (f 0 1) = blend 9 (f 5 0) 1 (f 5 1) ∨
  blend 9 (f 1 0) 1 (f 1 1) = blend 9 (f 6 0) 1 (f 6 1) ∨
  blend 6 (f 0 0) 5 (f 1 0) = blend 5 (f 5 0) 6 (f 6 0)

private instance (m : ℕ) : Decidable (obstruction m) := by
  unfold obstruction
  infer_instance

set_option maxHeartbeats 6000000 in
private theorem exhaustive : ∀ m : Fin 128, valid m = false → obstruction m := by
  decide +kernel

private theorem lifted_blend (r : ℤ) (a : Grid) (s : ℤ) (b : Grid) :
    (r:ℝ) • lift a + (s:ℝ) • lift b = lift (blend r a s b) := by
  ext i
  fin_cases i <;> norm_num [lift, blend] <;> ring

private theorem rung_collision {a b c d : Grid}
    (h : blend 9 a 1 b = blend 9 c 1 d) :
    (1 - (1/10:ℝ)) • lift a + (1/10:ℝ) • lift b =
    (1 - (1/10:ℝ)) • lift c + (1/10:ℝ) • lift d := by
  have hh := congrArg lift h
  rw [←lifted_blend, ←lifted_blend] at hh
  norm_num at hh
  linear_combination (norm := module) (1/10:ℝ) • hh

private theorem rail_collision {a b c d : Grid}
    (h : blend 6 a 5 b = blend 5 c 6 d) :
    (1 - (5/11:ℝ)) • lift a + (5/11:ℝ) • lift b =
    (1 - (6/11:ℝ)) • lift c + (6/11:ℝ) • lift d := by
  have hh := congrArg lift h
  rw [←lifted_blend, ←lifted_blend] at hh
  norm_num at hh
  linear_combination (norm := module) (1/11:ℝ) • hh

theorem rejected (m : Fin 128) (hm : valid m = false) : ¬ (sample m).fits := by
  intro he
  unfold Pose.fits at he
  have h₁ : (1/10:ℝ) ∈ Set.Icc 0 1 := by norm_num
  have h₅ : (5/11:ℝ) ∈ Set.Icc 0 1 := by norm_num
  have h₆ : (6/11:ℝ) ∈ Set.Icc 0 1 := by norm_num
  rcases exhaustive m hm with h|h|h|h|h|h
  · exact he.middle_ne (i:=0) (j:=4) (by decide) (by decide) (by decide) (congrArg lift h)
  · exact he.middle_ne (i:=1) (j:=5) (by decide) (by decide) (by decide) (congrArg lift h)
  · exact he.middle_ne (i:=2) (j:=6) (by decide) (by decide) (by decide) (congrArg lift h)
  · exact he.disjoint (.ax 0) (.ax 5) (by decide) (by decide) (by decide) (by decide)
      h₁ h₁ (rung_collision h)
  · exact he.disjoint (.ax 1) (.ax 6) (by decide) (by decide) (by decide) (by decide)
      h₁ h₁ (rung_collision h)
  · exact he.disjoint (.aa 0 1 rfl) (.aa 5 6 rfl) (by decide) (by decide) (by decide) (by decide)
      h₅ h₆ (rail_collision h)

assert_kernel_only rejected

end TetraStereo.Combinatorics.HexagonOrbit
