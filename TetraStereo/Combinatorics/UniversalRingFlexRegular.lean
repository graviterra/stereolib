import TetraStereo.Combinatorics.UniversalRingFlexAction
import TetraStereo.Combinatorics.UniversalRingFlexSeed
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# A concrete centre for every dihedral cycle action

The regular polygon of unit circumradius is an injective placement in
three-space with exactly equal edge lengths. Each rotation and reflection
acts on the full distance table, including every nonbonded pair.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip (V)
open DihedralGroup
noncomputable section

def regular (n : ℕ) [NeZero n] (i : ZMod n) : V :=
  let z : ℂ := ZMod.toCircle i
  !₂[z.re,z.im,0]

theorem regular_inj (n : ℕ) [NeZero n] : Function.Injective (regular n) := by
  intro i j e
  apply ZMod.injective_toCircle
  apply Subtype.ext
  exact Complex.ext (congrArg (fun v : V => v 0) e) (congrArg (fun v : V => v 1) e)

theorem regular_chord {n : ℕ} [NeZero n] (i j : ZMod n) :
    table (regular n) (i,j) = Complex.normSq (1 - (ZMod.toCircle (j-i) : ℂ)) := by
  have e : (ZMod.toCircle i : ℂ) - (ZMod.toCircle j : ℂ) =
      (ZMod.toCircle i : ℂ) * (1 - (ZMod.toCircle (j-i) : ℂ)) := by
    rw [mul_sub,mul_one,← Circle.coe_mul,← AddChar.map_add_eq_mul,add_sub_cancel]
  have h := congrArg Complex.normSq e
  rw [Complex.normSq_mul,Circle.normSq_coe,one_mul] at h
  rw [← h,Complex.normSq_apply]
  simp [table,regular,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  ring

private theorem reverse {n : ℕ} [NeZero n] (i j : ZMod n) :
    table (regular n) (i,j) = table (regular n) (j,i) := by
  simp only [table,norm_sub_rev (regular n i) (regular n j)]

theorem regular_edges (n : ℕ) [NeZero n] : EqualEdges cycle (regular n) := by
  have edge (i j : ZMod n) (a : cycle i j) :
      table (regular n) (i,j) = Complex.normSq (1 - (ZMod.toCircle (1 : ZMod n) : ℂ)) := by
    rcases a with rfl | rfl
    · rw [reverse,regular_chord,sub_sub_cancel]
    · rw [regular_chord,add_sub_cancel_left]
  exact fun i j k a b => (edge i j a).trans (edge i k b).symm

theorem regular_preserved (n : ℕ) [NeZero n] (g : DihedralGroup n) :
    Preserved (table (regular n)) (act n g) := by
  intro i j
  rcases g with k|k
  · rw [act_r,act_r,regular_chord,regular_chord,add_sub_add_right_eq_sub]
  · rw [act_sr,act_sr,reverse,regular_chord,regular_chord,
      neg_sub_neg,add_sub_add_right_eq_sub]

assert_kernel_only regular_inj
assert_kernel_only regular_chord
assert_kernel_only regular_edges
assert_kernel_only regular_preserved

end
end TetraStereo.Combinatorics.RingBoundary.Flex
