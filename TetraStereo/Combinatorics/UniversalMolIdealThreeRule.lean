import TetraStereo.Combinatorics.UniversalMolIdealThreeWalk
import TetraStereo.Combinatorics.UniversalMolIdealThreeIntervals
import TetraStereo.Combinatorics.UniversalMolIdealThreeSingle
import TetraStereo.Combinatorics.UniversalMolIdealThreeParse

/-!
# Scalar decision for all cyclic words with exactly three Z sites

A lone E bond has a circle of residuals. It cannot in general be
relaxed to the disk. Equal remaining counts and a quadratic test
resolve this case, including a second singleton. With no singleton,
three interval comparisons suffice.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
open HexagonStrip
open scoped InnerProductSpace
variable {s d : ℝ} {i j k : ℕ}

def ExceptionTest (s d : ℝ) (j k : ℕ) : Prop :=
  j = k ∧ 4*((k:ℝ)-1)^2*(2*s+d)^2 + 9*d^2 ≤ 36*(k:ℝ)^2*d^2

theorem singleton (hd : 0 < d) (hs : d < s) :
    Balance s d 1 j k ↔ ExceptionTest s d j k := by
  by_cases e : j = k
  · subst j
    rw [ExceptionTest,and_iff_right rfl]
    rcases k with _|⟨_|k⟩
    · constructor
      · intro h
        have b := strict hd hs (i:=1) (by decide) (bound hd h)
        omega
      · intro h
        norm_num at h
        nlinarith [sq_nonneg (2*s+d)]
    · constructor
      · intro _
        norm_num
        nlinarith [sq_nonneg d]
      exact fun _ => ones s d hd
    exact single hd _ (by omega)
  exact iff_of_false (fun h => e (equal_legs hd hs h)) (fun h => e h.1)

def Rule (s d : ℝ) (i j k : ℕ) : Prop :=
  if i = 1 then ExceptionTest s d j k
  else if j = 1 then ExceptionTest s d k i
  else if k = 1 then ExceptionTest s d i j
  else Windows s d i j k

theorem rule_iff (hd : 0 < d) (hs : d < s) :
    Rule s d i j k ↔ Balance s d i j k := by
  unfold Rule
  split
  · subst i; exact (singleton hd hs).symm
  split
  · subst j; rw [← singleton hd hs]
    exact ⟨fun t => rotate (rotate t),rotate⟩
  split
  · subst k; rw [← singleton hd hs]
    exact ⟨rotate,fun t => rotate (rotate t)⟩
  exact (disks hd (by assumption) (by assumption) (by assumption)).symm

theorem criterion (hd : 0 < d) (hs : d < s) (gs : List Geometry) (hg : gs.count .Z = 3) :
    Closes s d gs ↔ Rule s d (parse gs).1 (parse gs).2.1 (parse gs).2.2 := by
  rw [parse_iff s d gs hg,word_iff hd,rule_iff hd hs]

assert_kernel_only singleton
assert_kernel_only rule_iff
assert_kernel_only criterion
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
