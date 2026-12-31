import TetraStereo.Combinatorics.UniversalMolValenceCrystal
import TetraStereo.Combinatorics.UniversalMolValenceFrame

/-!
# The cyclic sulfoxide sign through the virtual-position compiler

This calculation uses only the local order O2, C2, C10 at S1.
Changing the first reference from incoming O2 to a virtual position
exchanges two slots. It must reverse the written parity to retain
the same measured shape. A positive orthorhombic conversion preserves
the sign, even if the three cell lengths vary independently.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal
open OneCenter HexagonStrip
noncomputable section

def cartesian (a b c : ℝ) (p : Fin 4 → V) (i : Fin 4) : V :=
  !₂[a*p i 0/100000,b*p i 1/100000,c*p i 2/100000]

theorem converted (a b c : ℝ) (p : Fin 4 → V) :
    volume (cartesian a b c p) = a*b*c/100000^3 * volume p := by
  simp [volume,det,cartesian,Matrix.cons_val_two]
  ring

variable {a b c : ℝ} {p : Fin 4 → V}

theorem negative (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : Box p) :
    volume (cartesian a b c p) < 0 := by
  rw [converted]
  exact mul_neg_of_pos_of_neg (by positivity) (lt_trans (bounds hp).2 (by norm_num))

/-- This is a parity for a chosen order of neighbours, before priority assignment. -/
def expected (incoming : Bool) : TetrahedralInputParity :=
  if incoming then .clockwise else .anticlockwise

theorem reading (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : Box p)
    (incoming : Bool) (t : TetrahedralInputParity) :
    (Frame.hand incoming (0 : Fin 4) 1 2 3 (MolFrame.sense t)).Holds (cartesian a b c p) ↔
      t = expected incoming := by
  have neg := negative ha hb hc hp
  let s := cartesian a b c p
  have flip : det (s 2-s 0) (s 1-s 0) (s 3-s 0) = -volume s := by
    unfold volume det
    ring
  change (Frame.hand incoming (0 : Fin 4) 1 2 3 (MolFrame.sense t)).Holds s ↔ _
  change volume s < 0 at neg
  cases incoming <;> cases t <;>
    simp only [Frame.hand,Constraint.Holds,MolFrame.sense,Sense.accepts,expected,
      Bool.false_eq_true,if_false,if_true,flip]
  all_goals
    simp [volume] at neg ⊢
    all_goals linarith

theorem pyramid (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : Box p)
    (incoming : Bool) (t : TetrahedralInputParity) :
    let q := cartesian a b c p
    Frame.Pyramid incoming t (q 0) (q 1) (q 2) (q 3) ↔ t = expected incoming := by
  exact (Frame.hand_iff (cartesian a b c p) incoming 0 1 2 3 t).symm.trans
    (reading ha hb hc hp incoming t)

assert_kernel_only converted
assert_kernel_only negative
assert_kernel_only reading
assert_kernel_only pyramid

end
end TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal
