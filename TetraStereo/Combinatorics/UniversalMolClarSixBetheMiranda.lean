import TetraStereo.Combinatorics.UniversalMolClarSixBetheBrouwer

/-! # An intermediate value theorem with opposite signs on parallel faces
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {J : Type*} {B u t : ℝ}

def clip (B t : ℝ) := min B (max (-B) t)

theorem clip_bounds (p : 0 < B) (t : ℝ) : -B ≤ clip B t ∧ clip B t ≤ B :=
  ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

theorem clip_root (p : 0 < B) (l : u = -B → 0 < t) (r : u = B → t < 0)
    (h : u = clip B (u+t)) : t = 0 := by
  have d := clip_bounds p (u+t)
  rw [←h] at d
  rcases lt_trichotomy t 0 with w|w|w
  · have z : -B < u := d.1.lt_of_ne fun e => (l e.symm).not_ge w.le
    exact (lt_irrefl u ((min_le_right B _).trans_lt
      (max_lt z (show u+t < u by linarith)) |>.trans_eq' h.symm)).elim
  · exact w
  have z : u < B := d.2.lt_of_ne fun e => (r e).not_ge w.le
  exact (lt_irrefl u ((lt_min z (lt_max_of_lt_right (show u < u+t by linarith))).trans_eq
    h.symm)).elim

theorem miranda [Fintype J] {f : Box J → Box J}
    (c : Continuous f) (p : 0 < B)
    (l : ∀ x i, x i = -B → 0 < f x i) (r : ∀ x i, x i = B → f x i < 0) :
    ∃ x, ∀ i, f x i = 0 := by
  let g (x : Box J) : Box J := fun i => clip B (x i + f x i)
  have e : Continuous g := continuous_pi fun i => continuous_const.min
    (continuous_const.max ((continuous_apply i).add ((continuous_apply i).comp c)))
  have v (x : Box J) : ‖g x‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg p.le).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (clip_bounds p _)
  obtain ⟨x,h⟩ := fixed e v
  exact ⟨x,fun i => clip_root p (l x i) (r x i) (congrFun h i)⟩

assert_kernel_only miranda
end
end TetraStereo.Clar.Six.Bethe
