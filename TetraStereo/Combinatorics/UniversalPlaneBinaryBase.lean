import TetraStereo.Combinatorics.UniversalPlanePhaseBase
import TetraStereo.Combinatorics.UniversalPlaneNAE

/-!
# The exact boundary between not-all-equal and binary permissions

When adjacent equal signs are allowed, alternating signs are allowed
too. Therefore excluding the uniform signs in this regime gives the
not-all-equal relation. In every other regime two pair permissions
exactly describe the entire ternary relation.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE

def Hard (l h : ℝ) := h-l < 1 ∧ Hub.adjacentCut l h ≤ h

variable {n m : ℕ}

def Allowed (C : Fin m → Clause n) (l h : ℝ) :=
  ∃ s : Fin n → Bool, ∀ j, Hub.Permits l h (eval s (C j).1)
    (eval s (C j).2.1) (eval s (C j).2.2)

private theorem cut_ge_two (l h : ℝ) : 2 ≤ Hub.adjacentCut l h :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))

theorem hard_permits {l h : ℝ} (hard : Hard l h) (a b c : Bool) :
    Hub.Permits l h a b c ↔ ¬ (a = b ∧ b = c) := by
  have high := (cut_ge_two _ _).trans hard.2
  have alt : 25/16 ≤ h := by linarith
  by_cases ac : a = c
  · subst c
    by_cases eq : a = b
    · subst b
      simp [Hub.Permits, not_le.mpr hard.1]
    simp [Hub.Permits, eq, alt]
  exact iff_of_true (by simpa only [Hub.Permits, ac, if_false] using hard.2)
    (fun eq => ac (eq.1.trans eq.2))

theorem hard_iff (C : Fin m → Clause n) (l h : ℝ) (hard : Hard l h) :
    Allowed C l h ↔ ∃ s, ∀ j, Accepts s (C j) := by
  simp only [Allowed, hard_permits hard, Accepts]

theorem binary_permits {l h : ℝ} (easy : ¬ Hard l h) (a b c : Bool) :
    Hub.Permits l h a b c ↔
      (if a = c then True else Hub.adjacentCut l h ≤ h) ∧
      (if a = b then 1 ≤ h-l ∧ 1 < h else 25/16 ≤ h) := by
  by_cases ac : a = c
  · simp only [Hub.Permits, ac, if_true, true_and]
  simp only [Hub.Permits, ac, if_false]
  apply Iff.intro _ And.left
  intro high
  have width : 1 ≤ h-l := le_of_not_gt (fun thin => easy ⟨thin, high⟩)
  have big := (cut_ge_two _ _).trans high
  refine ⟨high, ?_⟩
  split
  · exact ⟨width, by linarith⟩
  linarith

assert_kernel_only hard_permits
assert_kernel_only hard_iff
assert_kernel_only binary_permits

end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
