import TetraStereo.Combinatorics.UniversalMolDecalinMetric

/-!
# Distinguishing both fused-ring junctions on the same 28 atoms

The determinant uses the fourth ligand as origin. The SDF frame order
places the H last at both junctions. The written order of the ring
spelling in UniversalMolSpelling puts H first at the opening atom and
second at the next. Only the first permutation reverses orientation.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDecalin
open HexagonStrip Universal UniversalCarbon

local instance : NeZero graph.atomCount := ⟨by decide⟩

def volume (x : List Point) (a b c d : Atom) : ℚ :=
  (detExpr (minus (position a) (position d)) (minus (position b) (position d))
    (minus (position c) (position d))).evalQ (q x)

theorem volume_eq (x : List Point) (a b c d : Atom) :
    (volume x a b c d : ℝ) =
      det (pose x a - pose x d) (pose x b - pose x d) (pose x c - pose x d) := by
  simp only [volume,Expr.evalQ_cast,eval_detExpr,realize_minus]
  rfl

theorem hands211 :
    (Constraint.hand (1 : Atom) 10 2 6 .negative).Holds (pose vs211) ∧
    (Constraint.hand (8 : Atom) 0 11 3 .negative).Holds (pose vs211) := by
  simp only [Constraint.Holds,Sense.accepts,← volume_eq]
  norm_cast
  decide +kernel

theorem hands212 :
    (Constraint.hand (1 : Atom) 10 2 6 .negative).Holds (pose vs212) ∧
    (Constraint.hand (8 : Atom) 0 11 3 .positive).Holds (pose vs212) := by
  simp only [Constraint.Holds,Sense.accepts,← volume_eq]
  norm_cast
  decide +kernel

theorem sdf_volumes :
    volume vs211 1 2 6 10 = 8636659707494/1000000000000 ∧
    volume vs211 0 3 8 11 = -8592792812744/1000000000000 ∧
    volume vs212 1 2 6 10 = 8743775978678/1000000000000 ∧
    volume vs212 0 3 8 11 = 8682227165375/1000000000000 := by
  decide +kernel

theorem written_volumes (x : List Point) :
    volume x 10 2 6 1 = -volume x 1 2 6 10 ∧
    volume x 0 11 3 8 = volume x 0 3 8 11 := by
  have h (a b c d : V) :
      det (d-a) (b-a) (c-a) = -det (a-d) (b-d) (c-d) ∧
      det (a-c) (d-c) (b-c) = det (a-d) (b-d) (c-d) := by
    simp only [det,PiLp.sub_apply]
    constructor <;> ring
  constructor
  · apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_neg, volume_eq, volume_eq]
    exact (h _ _ _ _).1
  apply Rat.cast_injective (α := ℝ)
  rw [volume_eq, volume_eq]
  exact (h _ _ _ _).2

theorem swapped_fails :
    ¬ (Constraint.hand (8 : Atom) 0 11 3 .positive).Holds (pose vs211) ∧
    ¬ (Constraint.hand (8 : Atom) 0 11 3 .negative).Holds (pose vs212) := by
  have s := hands211.2
  have t := hands212.2
  simp only [Constraint.Holds, Sense.accepts] at s t ⊢
  exact ⟨not_lt.mpr s.le,not_lt.mpr t.le⟩

assert_kernel_only volume_eq
assert_kernel_only hands211
assert_kernel_only hands212
assert_kernel_only sdf_volumes
assert_kernel_only written_volumes
assert_kernel_only swapped_fails
end TetraStereo.Combinatorics.UniversalStereo.MolDecalin
